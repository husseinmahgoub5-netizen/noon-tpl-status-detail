// ==UserScript==
// @name         noon TPL Status Detail - bulk AWB to reference_nr
// @namespace    hussein.noon.tools
// @version      1.5.3
// @description  Paste many AWBs (or CR numbers) on the tpl_status_detail report and get the 3PL reference_nr of each one (plus client reference, customer phone with an Egyptian / not Egyptian check, carrier, status and last scan) in one table.
// @author       husseinmahgoub5-netizen
// @homepageURL  https://github.com/husseinmahgoub5-netizen/noon-tpl-status-detail
// @updateURL    https://raw.githubusercontent.com/husseinmahgoub5-netizen/noon-tpl-status-detail/main/noon-tpl-status-detail.user.js
// @downloadURL  https://raw.githubusercontent.com/husseinmahgoub5-netizen/noon-tpl-status-detail/main/noon-tpl-status-detail.user.js
// @match        https://express-control.noon.team/*
// @run-at       document-idle
// @grant        none
// ==/UserScript==
(function () {
  'use strict';
  if (window.__ntsdLoaded) return;
  window.__ntsdLoaded = true;

  var TAG = '[noon-tpl-tracker]';
  var PAGE_CODE = 'tpl_status_detail';
  var CARD_ID = 'ntsd-card';
  var STYLE_ID = 'ntsd-style';
  var LS_KEY = 'noonTplTracker.v1';
  var OPEN_KEY = 'noonTplTracker.open';
  var API = '/_svc/express-api-v1/control/report/tpl_status_detail'; // same endpoint the report page itself calls (GET ?noon_reference=<awb>)
  var CREQ_API = '/_svc/express-api-v1/control/search/creq-leg';     // same search the Control header search uses for a CR number (POST {creq_nr}); gives the CR's Client Reference
  var CR_RE = /^CR\d{2}N\d{2}M\d+$/i;                                 // CR02N02M10266366565: not accepted by the TPL report, needs the Client Reference (RPK-...)
  var CONC_START = 8, CONC_MIN = 2, CONC_MAX = 20; // adaptive concurrency: halves on 429, creeps back up on success
  var CONC_UP = 4;                                 // successes needed before one more slot is added
  var MAX_AWBS = 5000;
  var REQ_TIMEOUT_MS = 15000;
  var BATCH_SIZE = 20;      // refs asked in one report request (only when the report proved it accepts a list)
  var HUB_TTL_MS = 2000;    // how long the facility read from the page header is reused
  var NOT_FOUND_RE = /unable to find|not found|no shipment found|does not exist/i; // the report answers 400 with this text when the shipment is not in the 3PL system

  function log() { try { console.log.apply(console, [TAG].concat([].slice.call(arguments))); } catch (e) {} }
  function err() { try { console.error.apply(console, [TAG].concat([].slice.call(arguments))); } catch (e) {} }
  function now() { return performance.now(); }
  function sleep(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }
  function pad2(n) { return (n < 10 ? '0' : '') + n; }
  function str(v) { return v == null ? '' : String(v).trim(); }

  /* ---------------- time helpers ---------------- */
  function fmtLocal(ts) {
    var d = new Date(ts), hr = d.getHours();
    return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()) + ' ' + pad2(hr % 12 || 12) + ':' + pad2(d.getMinutes()) + ' ' + (hr >= 12 ? 'PM' : 'AM');
  }
  function parseUtc(v) { // event_timestamp is UTC without a timezone suffix
    if (!v) return 0;
    var s = String(v).trim();
    if (/^\d{4}-\d{2}-\d{2} /.test(s)) s = s.replace(' ', 'T');
    if (!/(z|[+-]\d{2}:?\d{2})$/i.test(s)) s += 'Z';
    var t = Date.parse(s);
    return isNaN(t) ? 0 : t;
  }
  function parseLocal(v) { // scanTime is local (Cairo) time
    if (!v) return 0;
    var t = Date.parse(String(v).trim().replace(' ', 'T'));
    return isNaN(t) ? 0 : t;
  }
  function ago(ts) {
    if (!ts) return '';
    var mins = Math.floor(Math.max(0, Date.now() - ts) / 60000);
    if (mins < 1) return '<1m';
    if (mins < 60) return mins + 'm';
    var hrs = Math.floor(mins / 60), m = mins % 60;
    if (hrs < 24) return hrs + 'h ' + m + 'm';
    return Math.floor(hrs / 24) + 'd ' + (hrs % 24) + 'h';
  }

  /* ---------------- input parsing ---------------- */
  function parseAwbs(text) {
    // duplicates are kept on purpose: every pasted line stays as its own row (duplicates share one lookup result)
    var out = [];
    String(text || '').split(/[\s,;|]+/).forEach(function (tok) {
      tok = tok.replace(/^["']+|["']+$/g, '');
      if (!tok) return;
      var k = tok.toLowerCase();
      out.push({ key: k, awb: tok });
    });
    return out;
  }

  /* ---------------- state ---------------- */
  var results = {};       // key -> compact result
  var currentList = [];   // [{key, awb}] in the order pasted
  var byKey = Object.create(null); // key -> awb (O(1) display lookup instead of scanning currentList for every AWB)
  var taValue = '';
  var activeFilter = null; // null | 'found' | 'multi' | 'noref' | 'notfound' | 'error'
  var running = false;
  var pending = {};
  var card = null, ui = null;
  var origFetch = null;
  var learned = {};       // x-facility / n-hub / x-locale / x-platform copied from the page's own requests
  var HDRS = { 'x-facility': 1, 'n-hub': 1, 'x-locale': 1, 'x-platform': 1 };
  var ctx = null;         // per-run bookkeeping: uniq keys, batch chunks, prefetched rows, phone memo

  /* ---------------- learn the x-facility header the page itself sends ---------------- */
  function learnOne(k, v) { k = String(k).toLowerCase(); if (HDRS[k] && v != null && v !== '') learned[k] = String(v); }
  function learnFrom(h) {
    try {
      if (!h) return;
      if (typeof h.forEach === 'function' && !Array.isArray(h)) h.forEach(function (v, k) { learnOne(k, v); });
      else if (Array.isArray(h)) h.forEach(function (p) { if (p) learnOne(p[0], p[1]); });
      else { for (var k in h) learnOne(k, h[k]); }
    } catch (e) {}
  }
  try {
    origFetch = window.fetch;
    if (typeof origFetch === 'function') {
      window.fetch = function (input, init) {
        try { if (input && input.headers) learnFrom(input.headers); if (init && init.headers) learnFrom(init.headers); } catch (e) {}
        return origFetch.apply(this, arguments);
      };
    }
    var origSRH = XMLHttpRequest.prototype.setRequestHeader;
    XMLHttpRequest.prototype.setRequestHeader = function (k, v) {
      try { learnOne(k, v); } catch (e) {}
      return origSRH.apply(this, arguments);
    };
  } catch (e) { err('hook failed', e); }

  var hubCache = { v: '', t: 0 };
  function currentHub() { // the facility picked in the page header, e.g. CAI-G5
    var t = Date.now();
    if (t - hubCache.t < HUB_TTL_MS) return hubCache.v; // read once instead of on every single request
    var v = '';
    var c = document.querySelectorAll('[role="combobox"]');
    for (var i = 0; i < c.length; i++) { var x = (c[i].textContent || '').trim(); if (/^[A-Z]{2,4}-[A-Z0-9]+$/.test(x)) { v = x; break; } }
    hubCache = { v: v, t: t };
    return v;
  }

  /* ---------------- one lookup ---------------- */
  function reportHeaders() {
    var headers = { 'accept': '*/*', 'content-type': 'application/json' };
    var fac = currentHub() || learned['x-facility'];
    if (fac) headers['x-facility'] = fac;
    return headers;
  }
  // A shipment that is not in the 3PL system comes back as a 400 whose body says "Unable to find 3PL shipment - noon_reference: ...".
  // That is a normal "not found", not a failure: the row is shown as Not found instead of Error. Any other 400 stays an error.
  async function notFoundBody(res) {
    try {
      var txt = await res.text();
      return NOT_FOUND_RE.test(txt) ? { json: { rows: [] }, notFound: true, note: '3PL shipment not found' } : null;
    } catch (e) { return null; }
  }
  async function fetchOne(awb) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, REQ_TIMEOUT_MS);
    try {
      var res = await origFetch.call(window, API + '?noon_reference=' + encodeURIComponent(awb), { method: 'GET', headers: reportHeaders(), credentials: 'same-origin', priority: 'high', signal: ctl ? ctl.signal : undefined });
      if (res.status === 429) return { rate: true };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'HTTP ' + res.status };
      if (!res.ok) return (res.status === 400 ? await notFoundBody(res) : null) || { error: 'HTTP ' + res.status };
      return { json: await res.json() };
    } catch (e) { return { error: e && e.name === 'AbortError' ? 'timeout' : String((e && e.message) || e) }; }
    finally { clearTimeout(to); }
  }

  /* ---------------- several refs in one report request (same endpoint, list form) ---------------- */
  var batch = { checked: false, field: null, style: null }; // field = row property carrying the AWB, style = 'repeat' | 'comma'
  function rowsOf(json) { return json && Array.isArray(json.rows) ? json.rows : (Array.isArray(json) ? json : []); }
  function reportUrl(refs, style) {
    if (style === 'comma') return API + '?noon_reference=' + encodeURIComponent(refs.join(','));
    return API + '?' + refs.map(function (r) { return 'noon_reference=' + encodeURIComponent(r); }).join('&');
  }
  async function fetchMany(refs, style) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, REQ_TIMEOUT_MS);
    try {
      var res = await origFetch.call(window, reportUrl(refs, style), { method: 'GET', headers: reportHeaders(), credentials: 'same-origin', priority: 'high', signal: ctl ? ctl.signal : undefined });
      if (res.status === 429) return { rate: true };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'HTTP ' + res.status };
      if (!res.ok) return { error: 'HTTP ' + res.status }; // a list that mixes found and missing refs can be refused as a whole: the refs are then asked one by one
      return { json: await res.json() };
    } catch (e) { return { error: e && e.name === 'AbortError' ? 'timeout' : String((e && e.message) || e) }; }
    finally { clearTimeout(to); }
  }
  function groupRows(json, field) { // key -> rows, using the row property that names the AWB; null when a row cannot be attributed
    var rows = rowsOf(json), map = {};
    for (var i = 0; i < rows.length; i++) {
      var v = str(rows[i] && rows[i][field]);
      if (!v) return null;
      var k = v.toLowerCase();
      (map[k] || (map[k] = [])).push(rows[i]);
    }
    return map;
  }
  function rowSig(x) {
    var o = {}, ks = Object.keys(x || {}).sort();
    for (var i = 0; i < ks.length; i++) { var v = x[ks[i]]; o[ks[i]] = (v && typeof v === 'object') ? JSON.stringify(v) : v; }
    return JSON.stringify(o);
  }
  function sameRows(a, b) {
    if (!a || !b || a.length !== b.length) return false;
    var sa = a.map(rowSig).sort(), sb = b.map(rowSig).sort();
    for (var i = 0; i < sa.length; i++) if (sa[i] !== sb[i]) return false;
    return true;
  }
  function attributionFields(rowsA, a, rowsB, b) {
    var out = [], first = rowsA[0] || {};
    Object.keys(first).forEach(function (f) {
      var okA = rowsA.every(function (x) { return str(x && x[f]).toLowerCase() === a.toLowerCase(); });
      if (!okA) return;
      var okB = rowsB.every(function (x) { return str(x && x[f]).toLowerCase() === b.toLowerCase(); });
      if (okB) out.push(f);
    });
    out.sort(function (x, y) { return (/noon_reference/i.test(y) ? 1 : 0) - (/noon_reference/i.test(x) ? 1 : 0); });
    return out;
  }
  // One-off check that the report answers several refs at once and that every row can be traced back to its AWB.
  // Only a verified batch is used; anything else keeps the exact single request behaviour.
  async function probeBatch(uniq) {
    var ka = uniq[0], kb = uniq[1];
    var ra = await fetchOne(displayOf(ka)), rb = await fetchOne(displayOf(kb));
    if (ctx) { ctx.prefetched[ka] = ra; ctx.prefetched[kb] = rb; }
    if (!ra.json || !rb.json) return;                    // rate / auth / error: decide on a later run
    var rowsA = rowsOf(ra.json), rowsB = rowsOf(rb.json);
    if (!rowsA.length || !rowsB.length) return;          // nothing to compare: decide on a later run
    var fields = attributionFields(rowsA, displayOf(ka), rowsB, displayOf(kb));
    if (!fields.length) { batch.checked = true; return; }
    var styles = ['repeat', 'comma'];
    for (var fi = 0; fi < fields.length && fi < 3; fi++) {
      for (var si = 0; si < styles.length; si++) {
        var pr = await fetchMany([displayOf(ka), displayOf(kb)], styles[si]);
        if (!pr.json) { if (pr.auth || pr.rate) return; continue; }
        var map = groupRows(pr.json, fields[fi]);
        if (!map) continue;
        if (sameRows(map[ka], rowsA) && sameRows(map[kb], rowsB)) { // same rows, in one request: safe to batch
          batch.field = fields[fi]; batch.style = styles[si]; batch.checked = true;
          log('report accepts a list (' + styles[si] + ' on ' + fields[fi] + ')');
          return;
        }
      }
    }
    batch.checked = true; // asked, does not accept a list: single requests from now on
  }
  function chunkPromise(ci) {
    if (ctx.chunks[ci]) return ctx.chunks[ci];
    var from = ci * BATCH_SIZE, refs = [];
    for (var i = from; i < Math.min(from + BATCH_SIZE, ctx.uniq.length); i++) refs.push(displayOf(ctx.uniq[i]));
    var p = fetchMany(refs, batch.style).then(function (r) {
      if (r.json) {
        var map = groupRows(r.json, batch.field);
        return map ? { map: map } : { error: 'unattributable batch response' };
      }
      return r;
    });
    ctx.chunks[ci] = p;
    return p;
  }
  async function rowsFor(awb, key, idx) {
    if (ctx && ctx.prefetched && ctx.prefetched[key]) { var pre = ctx.prefetched[key]; delete ctx.prefetched[key]; return pre; }
    if (!batch.field || idx == null) return fetchOne(awb);
    var res = await chunkPromise(Math.floor(idx / BATCH_SIZE));
    if (res.map) {
      var rows = res.map[key];
      if (rows) return { json: { rows: rows } };
      return fetchOne(awb);            // not in the batch answer: ask for it alone (never assume "not found")
    }
    if (res.rate || res.auth) batch.field = null; // the list form is unusable right now: single requests again
    return fetchOne(awb);
  }

  // The Control header search: POST /control/search/creq-leg with {creq_nr: "CR..."} (CR number) or {client_ref: "..."} (client reference).
  // One creq-leg response per input gives everything we read from creq-leg (client reference, customer phone).
  async function creqSearch(body) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var headers = { 'accept': '*/*', 'content-type': 'application/json', 'x-locale': learned['x-locale'] || 'uae-en', 'x-platform': learned['x-platform'] || 'web' };
    var hub = currentHub() || learned['n-hub'];
    if (hub) headers['n-hub'] = hub;
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, REQ_TIMEOUT_MS);
    try {
      var res = await origFetch.call(window, CREQ_API, { method: 'POST', headers: headers, body: JSON.stringify(body), credentials: 'same-origin', priority: 'high', signal: ctl ? ctl.signal : undefined });
      if (res.status === 429) return { rate: true };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'creq-leg HTTP ' + res.status };
      if (!res.ok) return { error: 'creq-leg HTTP ' + res.status };
      var json = await res.json();
      return { list: (json && Array.isArray(json.rows)) ? json.rows : [] };
    } catch (e) { return { error: e && e.name === 'AbortError' ? 'creq-leg timeout' : String((e && e.message) || e) }; }
    finally { clearTimeout(to); }
  }
  function clientRefsFrom(list) {
    var refs = [];
    list.forEach(function (x) {
      [x && x.creq && x.creq.client_ref, x && x.creq_leg && x.creq_leg.client_ref].forEach(function (v) { v = str(v); if (v && refs.indexOf(v) < 0) refs.push(v); });
    });
    return refs;
  }
  function phonesFrom(list) { // the customer's phone: addresses of a person (the client / warehouse address carries a short code such as 921)
    var out = [];
    list.forEach(function (x) {
      var creq = (x && x.creq) || {}, leg = (x && x.creq_leg) || {};
      [creq.addr_src, creq.addr_dst, leg.addr].forEach(function (a) {
        if (!a || typeof a !== 'object') return;
        if (a.customer_type && String(a.customer_type).toLowerCase() !== 'person') return;
        var p = str(a.phone || a.customer_phone || a.giver_phone);
        if (p && out.indexOf(p) < 0) out.push(p);
      });
    });
    return out;
  }

  /* ---------------- phone check: Egyptian or not ---------------- */
  var CC = { '966': 'SA', '971': 'AE', '965': 'KW', '974': 'QA', '973': 'BH', '968': 'OM', '962': 'JO', '961': 'LB', '970': 'PS', '964': 'IQ', '963': 'SY', '967': 'YE', '249': 'SD', '218': 'LY', '212': 'MA', '213': 'DZ', '216': 'TN', '251': 'ET', '254': 'KE', '234': 'NG', '880': 'BD', '977': 'NP', '98': 'IR', '93': 'AF', '90': 'TR', '91': 'IN', '92': 'PK', '94': 'LK', '86': 'CN', '81': 'JP', '82': 'KR', '63': 'PH', '61': 'AU', '49': 'DE', '44': 'UK', '39': 'IT', '34': 'ES', '33': 'FR', '27': 'ZA', '7': 'RU', '1': 'US/CA' };
  var EG_MOBILE = /^1[0125]\d{8}$/, EG_LAND = /^[2-9]\d{7,8}$/;
  function egyOk(nat, how) {
    if (EG_MOBILE.test(nat)) return { kind: 'egy', label: 'Egyptian', title: 'Egyptian mobile number (' + how + ')' };
    if (EG_LAND.test(nat)) return { kind: 'egy', label: 'Egyptian (landline)', title: 'Egyptian landline (' + how + ')' };
    return null;
  }
  function foreignOf(d) {
    for (var n = 3; n >= 1; n--) { var c = d.slice(0, n); if (CC[c]) return { kind: 'foreign', label: 'Not Egyptian (+' + c + ' ' + CC[c] + ')', title: 'Country code +' + c + ' (' + CC[c] + ')' }; }
    return { kind: 'foreign', label: 'Not Egyptian (+' + d.slice(0, 3) + ')', title: 'Country code +' + d.slice(0, 3) };
  }
  var phoneCache = Object.create(null); // the same numbers are classified again on every render
  function phoneInfo(raw) {
    var s = String(raw == null ? '' : raw).replace(/[\u0660-\u0669]/g, function (c) { return String(c.charCodeAt(0) - 0x0660); }).replace(/[\u06f0-\u06f9]/g, function (c) { return String(c.charCodeAt(0) - 0x06f0); }).trim();
    var cached = phoneCache[s];
    if (cached) return cached;
    var intl = /^(\+|00)/.test(s), d = s.replace(/\D/g, '');
    if (/^00/.test(s)) d = d.replace(/^00/, '');
    var bad = { kind: 'unclear', label: 'Check format', title: 'Cannot tell the country from this number' };
    var out;
    if (!d) out = bad;
    else if (intl) {
      if (d.indexOf('20') === 0) out = egyOk(d.slice(2), '+20') || { kind: 'unclear', label: 'Check format', title: '+20 number with an unexpected prefix or length' };
      else out = foreignOf(d);
    }
    else if (d.length === 12 && d.indexOf('20') === 0 && EG_MOBILE.test(d.slice(2))) out = egyOk(d.slice(2), 'country code 20 without +');
    else if (d.charAt(0) === '0') out = egyOk(d.slice(1), 'local format') || bad;
    else if (EG_MOBILE.test(d)) out = { kind: 'egy', label: 'Egyptian', title: 'Egyptian mobile number (written without the leading 0)' };
    else if (d.length >= 11 && CC[d.slice(0, 3)]) out = foreignOf(d);
    else out = bad;
    if (Object.keys(phoneCache).length > 5000) phoneCache = Object.create(null);
    phoneCache[s] = out;
    return out;
  }
  function phoneKinds(r) { return r.phones.map(function (p) { return phoneInfo(p).kind; }); }
  function phoneDisplay(raw) { // the tracker table shows Egyptian numbers as +20-10-64257955
    var s = String(raw == null ? '' : raw).trim();
    if (!s) return '';
    var info = phoneInfo(s);
    if (info.kind !== 'egy') return s;
    var d = s.replace(/\D/g, '');
    if (/^00/.test(d)) d = d.replace(/^00/, '');
    if (d.indexOf('20') === 0) d = d.slice(2); else if (d.charAt(0) === '0') d = d.slice(1);
    return d.length > 2 ? '+20-' + d.slice(0, 2) + '-' + d.slice(2) : s;
  }
  function phoneLocal(raw) { // the sheet copy pastes the same number as 01064257955 (starts with 0, so the sheet keeps it as text)
    var s = String(raw == null ? '' : raw).trim();
    var info = phoneInfo(s);
    if (!s || info.kind !== 'egy') return s;
    var d = s.replace(/\D/g, '');
    if (/^00/.test(d)) d = d.replace(/^00/, '');
    if (d.indexOf('20') === 0) d = d.slice(2); else if (d.charAt(0) === '0') d = d.slice(1);
    return d.length > 2 ? '0' + d : s;
  }

  async function lookup(awb, key, idx) {
    if (CR_RE.test(awb)) { // CR number: the creq-leg search gives the Client Reference (asked to the report) and the phone, in one response
      var sr = await creqSearch({ creq_nr: awb });
      if (!sr.list) return sr;
      var refs = clientRefsFrom(sr.list), phones = phonesFrom(sr.list);
      if (!sr.list.length) return { json: { rows: [] }, via: [], phones: [], note: 'no result in creq-leg for this CR' };
      if (!refs.length) return { json: { rows: [] }, via: [], phones: phones, note: 'creq-leg returned no client reference for this CR' };
      var use = refs.slice(0, 3);
      var got = await Promise.all(use.map(function (ref) { return fetchOne(ref); })); // one round trip instead of three, same order
      var rows = [];
      for (var i = 0; i < got.length; i++) {
        if (!got[i].json) return got[i]; // rate limit / auth / error: the whole CR is retried
        rows = rows.concat(Array.isArray(got[i].json.rows) ? got[i].json.rows : []);
      }
      return { json: { rows: rows }, via: refs, phones: phones };
    }
    var r = await rowsFor(awb, key, idx); // AWB / client reference: the report (one request for the whole batch when supported), then ONE creq-leg search for the phone
    if (!r.json) return r;
    var crefs = [];
    rowsOf(r.json).forEach(function (x) { var c = str(x && x.client_reference_nr); if (c && crefs.indexOf(c) < 0) crefs.push(c); });
    var ident = crefs[0] || awb;
    var memoKey = 'ref:' + String(ident).toLowerCase();
    var memo = ctx && ctx.legMemo[memoKey]; // several AWBs of one order share the client reference: ask creq-leg once
    if (memo) { r.phones = memo.phones.slice(); r.pnote = memo.pnote; return r; }
    var sr2 = await creqSearch({ client_ref: ident });
    if (sr2.rate) return { rate: true };
    if (sr2.auth) return sr2;
    if (sr2.list) { r.phones = phonesFrom(sr2.list); if (!r.phones.length) r.pnote = sr2.list.length ? 'no customer phone in creq-leg' : 'no result in creq-leg'; }
    else { r.phones = []; r.pnote = 'phone lookup failed: ' + (sr2.error || ''); }
    if (ctx && sr2.list) ctx.legMemo[memoKey] = { phones: r.phones.slice(), pnote: r.pnote || '' };
    return r;
  }

  function summarize(json, awb) {
    var rows = json && Array.isArray(json.rows) ? json.rows : (Array.isArray(json) ? json : []);
    var r = { awb: awb, at: Date.now(), n: rows.length, refs: [], cref: [], carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, state: 'notfound' };
    if (!rows.length) return r;
    var latest = null, latestTs = -1;
    rows.forEach(function (x) {
      var ref = str(x.reference_nr);
      if (ref && r.refs.indexOf(ref) < 0) r.refs.push(ref);
      var cref = str(x.client_reference_nr);
      if (cref && r.cref.indexOf(cref) < 0) r.cref.push(cref);
      var ts = parseUtc(x.event_timestamp) || parseLocal(x.scanTime);
      if (ts > latestTs) { latestTs = ts; latest = x; }
    });
    latest = latest || rows[0];
    r.carrier = str(latest.carrier || rows[0].carrier);
    r.service = str(latest.service_type || rows[0].service_type);
    r.status = str(latest.status || rows[0].status);
    r.scan = str(latest.scanType || latest.carrier_status);
    r.loc = str(latest.scanNetworkName);
    r.ts = latestTs > 0 ? latestTs : 0;
    r.state = r.refs.length ? 'found' : 'noref'; // several reference_nr for one AWB is still "found" (the row marks them with the red multiple badge)
    return r;
  }

  /* ---------------- persistence ---------------- */
  var saveTimer = null;
  function compactResults() { // customer phone numbers are NOT written to the browser storage
    var o = {};
    Object.keys(results).forEach(function (k) { var e = results[k], c = {}; for (var f in e) { if (f !== 'phones' && f !== 'pnote') c[f] = e[f]; } o[k] = c; });
    return o;
  }
  function persist() {
    clearTimeout(saveTimer);
    saveTimer = setTimeout(function () {
      try { localStorage.setItem(LS_KEY, JSON.stringify({ v: 1, text: taValue, results: compactResults(), savedAt: Date.now() })); }
      catch (e) { err('save failed', e); }
    }, 250);
  }
  function rebuildIndex() {
    byKey = Object.create(null);
    for (var i = 0; i < currentList.length; i++) { var k = currentList[i].key; if (byKey[k] == null) byKey[k] = currentList[i].awb; }
  }
  function restore() {
    try {
      var raw = localStorage.getItem(LS_KEY);
      if (!raw) return;
      var o = JSON.parse(raw);
      if (o && o.v === 1) {
        taValue = o.text || ''; results = o.results || {}; currentList = parseAwbs(taValue); rebuildIndex();
        // a saved "HTTP 400" is the report's "Unable to find 3PL shipment": it is a Not found row, not an Error
        Object.keys(results).forEach(function (k) {
          var e = results[k];
          if (e && e.state === 'error' && /^HTTP 400$/.test(str(e.err))) { e.state = 'notfound'; e.err = '3PL shipment not found'; }
          if (e && e.state === 'multi') e.state = 'found'; // older saves used "multi" for several reference_nr
        });
      }
    } catch (e) { err('restore failed', e); }
  }
  function readOpen() { try { return localStorage.getItem(OPEN_KEY) === '1'; } catch (e) { return false; } }

  /* ---------------- rows ---------------- */
  var LABEL = { found: 'Found', multi: 'Duplicated refs', noref: 'No reference', notfound: 'Not found', error: 'Error' };
  var COLOR = { found: '#d6f5d6', multi: '#ffd0cb', noref: '#fff4bf', notfound: '#eceef2', error: '#ffdbe5' };
  var ORDER = ['found', 'multi', 'noref', 'notfound']; // no Error chip: a failed lookup is shown on its own row only

  function allRows() {
    var dupCounts = Object.create(null); // how many times each AWB appears in the pasted list
    for (var di = 0; di < currentList.length; di++) { var dk = currentList[di].key; dupCounts[dk] = (dupCounts[dk] || 0) + 1; }
    return currentList.map(function (it) {
      var r = results[it.key];
      var row = { key: it.key, awb: it.awb, state: 'unchecked', dup: dupCounts[it.key] > 1, refs: [], via: [], cref: [], phones: [], pnote: '', carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, n: 0, err: '' };
      if (pending[it.key]) { row.state = 'pending'; return row; }
      if (!r) return row;
      row.state = r.state || 'error'; row.refs = r.refs || []; row.via = r.via || []; row.cref = (r.via && r.via.length) ? r.via : (r.cref || []); row.phones = r.phones || []; row.pnote = r.pnote || ''; row.carrier = r.carrier || ''; row.service = r.service || '';
      row.status = r.status || ''; row.scan = r.scan || ''; row.loc = r.loc || ''; row.ts = r.ts || 0; row.n = r.n || 0; row.err = r.err || '';
      return row;
    });
  }
  function rowVisible(r) {
    if (!activeFilter) return true;
    if (activeFilter === 'multi') return r.dup;                 // Multiple refs = the AWB was pasted more than once
    if (activeFilter === 'nonegy') return phoneKinds(r).indexOf('foreign') >= 0;
    if (activeFilter === 'phoneunclear') return phoneKinds(r).indexOf('unclear') >= 0;
    return r.state === activeFilter;
  }
  function refsText(r, sep) { return r.refs.join(sep); }

  /* ---------------- UI ---------------- */
  function h(tag, props) {
    var el = document.createElement(tag);
    if (props) for (var k in props) {
      var v = props[k];
      if (k === 'class') el.className = v;
      else if (k === 'style') el.style.cssText = v;
      else if (k.slice(0, 2) === 'on') el.addEventListener(k.slice(2), v);
      else if (v !== false && v != null) el.setAttribute(k, v);
    }
    for (var i = 2; i < arguments.length; i++) {
      var c = arguments[i];
      if (c == null || c === false) continue;
      el.appendChild(c.nodeType ? c : document.createTextNode(String(c)));
    }
    return el;
  }
  var CSS = [
    '#ntsd-card{background:#fff;border:1px solid #e2e5f1;border-radius:10px;padding:12px 14px;margin:12px 0;font-family:"Segoe UI",Arial,sans-serif;font-size:13px;color:#404553;box-sizing:border-box;max-width:100%}',
    '#ntsd-card *{box-sizing:border-box}',
    '#ntsd-card .ntsd-head{display:flex;align-items:center;gap:8px;cursor:pointer;user-select:none;outline:none}',
    '#ntsd-card.ntsd-open .ntsd-head{margin-bottom:8px}',
    '#ntsd-card .ntsd-title{font-weight:600;font-size:14px}',
    '#ntsd-card .ntsd-chev{display:inline-block;width:14px;color:#7e859b;font-size:12px}',
    '#ntsd-card .ntsd-sum{margin-left:auto;font-size:12px;color:#7e859b}',
    '#ntsd-card:not(.ntsd-open) .ntsd-body{display:none}',
    '#ntsd-card:not(.ntsd-open){padding-top:9px;padding-bottom:9px}',
    '#ntsd-card textarea{width:100%;min-height:84px;max-height:240px;resize:vertical;border:1px solid #e2e5f1;border-radius:6px;padding:8px 10px;font:12.5px/1.4 Consolas,"Segoe UI",monospace;color:#404553}',
    '#ntsd-card .ntsd-btns{display:flex;flex-wrap:wrap;gap:8px;margin:8px 0}',
    '#ntsd-card button.ntsd-b{border:1px solid #cfd4e6;background:#fff;color:#404553;border-radius:6px;padding:6px 12px;font:600 12.5px "Segoe UI",Arial,sans-serif;cursor:pointer}',
    '#ntsd-card button.ntsd-b:hover{background:#f3f5fb}',
    '#ntsd-card button.ntsd-b:disabled{opacity:.5;cursor:default}',
    '#ntsd-card button.ntsd-p{background:#3866df;border-color:#3866df;color:#fff}',
    '#ntsd-card button.ntsd-p:hover{background:#2f57c0}',
    '#ntsd-card .ntsd-prog{min-height:18px;color:#5b6477;font-size:12.5px;margin:2px 0 8px}',
    '#ntsd-card .ntsd-counts{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px}',
    '#ntsd-card .ntsd-cnt{border-radius:12px;padding:3px 10px;font-size:12px;font-weight:600;color:#2b3440}',
    '#ntsd-card .ntsd-cnt.z{opacity:.45}',
    '#ntsd-card .ntsd-cnt.ntsd-click{cursor:pointer;user-select:none;outline:none}',
    '#ntsd-card .ntsd-cnt.ntsd-click:hover{filter:brightness(.95)}',
    '#ntsd-card .ntsd-cnt.z.ntsd-click{cursor:default}',
    '#ntsd-card .ntsd-cnt.act{box-shadow:0 0 0 2px #3866df;opacity:1}',
    '#ntsd-card .ntsd-wrap{overflow-x:auto}',
    '#ntsd-card table.ntsd-t{width:100%;border-collapse:collapse}',
    '#ntsd-card .ntsd-t th{text-align:left;font-size:11.5px;color:#7e859b;font-weight:600;padding:6px 8px;border-bottom:1px solid #e2e5f1;white-space:nowrap}',
    '#ntsd-card .ntsd-t td{padding:6px 8px;border-bottom:1px solid rgba(0,0,0,.06);vertical-align:top;color:#2b3440}',
    '#ntsd-card .ntsd-copy{cursor:pointer;font-family:Consolas,monospace;font-weight:600;white-space:nowrap}',
    '#ntsd-card .ntsd-copy:hover{text-decoration:underline}',
    '#ntsd-card .ntsd-sub{font-size:11px;color:#5b6477}',
    '#ntsd-card .ntsd-multi{display:inline-block;margin-left:6px;padding:1px 8px;border-radius:999px;background:#d93025;color:#fff;font-size:11px;font-weight:700}',
    '#ntsd-card .ntsd-ago{display:inline-block;margin-left:8px;padding:1px 9px;border-radius:999px;background:rgba(255,255,255,.85);color:#17406b;font-size:11px;font-weight:700;white-space:nowrap;vertical-align:1px;box-shadow:0 0 0 1px rgba(0,0,0,.07)}',
    '#ntsd-card .ntsd-re{border:0;background:transparent;cursor:pointer;font-size:15px;color:#3866df;padding:0 4px}',
    '#ntsd-card .ntsd-re:disabled{opacity:.4;cursor:default}',
    '#ntsd-card .ntsd-pk{display:inline-block;margin-top:2px;padding:0 8px;border-radius:999px;font-size:11px;font-weight:700;white-space:nowrap}',
    '#ntsd-card .ntsd-pk-egy{background:#d6f5d6;color:#14532d}',
    '#ntsd-card .ntsd-pk-foreign{background:#d93025;color:#fff}',
    '#ntsd-card .ntsd-pk-unclear{background:#ffe9a8;color:#7a5600}',
    '#ntsd-card .ntsd-empty td{text-align:center;color:#7e859b;padding:14px}',
    '@media (max-width:640px){#ntsd-card{padding:10px}#ntsd-card .ntsd-c-hide{display:none}#ntsd-card .ntsd-t td,#ntsd-card .ntsd-t th{padding:5px 5px;font-size:12px}}'
  ].join('\n');

  function copyText(text) {
    function fallback() {
      var ta = h('textarea', { style: 'position:fixed;left:-9999px;top:0' });
      ta.value = text; document.body.appendChild(ta); ta.select();
      try { document.execCommand('copy'); } catch (e) {}
      ta.remove();
    }
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(text).catch(fallback);
      else fallback();
    } catch (e) { fallback(); }
  }
  function setProg(t) { if (ui) ui.prog.textContent = t; }

  function filterName() { return activeFilter ? (activeFilter === 'nonegy' ? 'Not Egyptian phone' : activeFilter === 'phoneunclear' ? 'Phone unclear' : (LABEL[activeFilter] || activeFilter)) : ''; }
  function setFilter(key) { activeFilter = (key === activeFilter) ? null : key; render(); }
  function chip(label, key, n, style, title) {
    var on = key !== null && activeFilter === key;
    var ok = n || on || key === null;
    return h('span', {
      class: 'ntsd-cnt ntsd-click' + (n || key === null ? '' : ' z') + (on ? ' act' : ''), style: style, title: title || (key === null ? 'Show all' : 'Click to filter / click again to clear'),
      role: 'button', tabindex: '0', 'aria-pressed': on ? 'true' : 'false',
      onclick: function () { if (ok) setFilter(key); },
      onkeydown: function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); if (ok) setFilter(key); } }
    }, label + ' ' + n);
  }

  var renderTimer = null;
  function scheduleRender() {
    if (renderTimer) return;
    // while a big list is being looked up the table is redrawn less often: the requests, not the DOM, set the pace
    var delay = currentList.length > 900 ? 1000 : currentList.length > 300 ? 400 : 80;
    renderTimer = setTimeout(function () { renderTimer = null; render(); }, delay);
  }

  function render() {
    if (!ui) return;
    try {
      var rows = allRows();
      var counts = {}; ORDER.forEach(function (s) { counts[s] = 0; });
      rows.forEach(function (r) { if (counts[r.state] != null) counts[r.state]++; });
      var shown = rows.filter(rowVisible);
      ui.sum.textContent = rows.length ? (activeFilter ? shown.length + ' of ' + rows.length + ' AWBs \u00b7 ' + filterName() : rows.length + ' AWBs') + (running ? ' \u00b7 running...' : '') : '';
      ui.counts.textContent = '';
      ui.counts.appendChild(chip('Total', null, rows.length, 'background:#eef0f7', 'Show all'));
      var dups = 0;
      rows.forEach(function (r) { if (r.dup) dups++; });
      ORDER.forEach(function (s) {
        if (s === 'multi') ui.counts.appendChild(chip(LABEL.multi, 'multi', dups, 'background:' + COLOR.multi + ';color:#a4160c', 'AWB pasted more than once in the list - click to filter'));
        else ui.counts.appendChild(chip(LABEL[s], s, counts[s], 'background:' + COLOR[s]));
      });
      var nonEgy = 0, unclearPh = 0;
      rows.forEach(function (r) { var k = phoneKinds(r); if (k.indexOf('foreign') >= 0) nonEgy++; if (k.indexOf('unclear') >= 0) unclearPh++; });
      ui.counts.appendChild(chip('Not Egyptian phone', 'nonegy', nonEgy, 'background:#ffd0cb;color:#a4160c', 'Customer phone is not an Egyptian number - click to filter'));
      ui.counts.appendChild(chip('Phone unclear', 'phoneunclear', unclearPh, 'background:#fff4bf', 'Phone format could not be classified - click to filter'));
      ui.tbody.textContent = '';
      if (!shown.length && rows.length) ui.tbody.appendChild(h('tr', { class: 'ntsd-empty' }, h('td', { colspan: '10' }, 'No rows match this filter')));
      var frag = document.createDocumentFragment(); // one DOM insertion for the whole table instead of one per cell
      shown.forEach(function (r) {
        var bg = r.state === 'found' ? '' : (COLOR[r.state] ? 'background:' + COLOR[r.state] : '');
        var tr = h('tr', { style: bg });
        tr.appendChild(h('td', { class: 'ntsd-copy', title: 'Click to copy', onclick: function () { copyText(r.awb); setProg('Copied ' + r.awb); } }, r.awb));
        var crCell = h('td');
        if (r.state === 'pending') crCell.appendChild(document.createTextNode('...'));
        else if (r.cref.length) r.cref.forEach(function (c) { crCell.appendChild(h('div', { class: 'ntsd-copy', title: r.via.length ? 'Client Reference found in creq-leg for the CR number - click to copy' : 'Client reference returned by the report - click to copy', onclick: function () { copyText(c); setProg('Copied ' + c); } }, c)); });
        else crCell.appendChild(document.createTextNode('-'));
        tr.appendChild(crCell);
        var refCell = h('td');
        if (r.state === 'pending') refCell.appendChild(document.createTextNode('...'));
        else if (r.refs.length) {
          r.refs.forEach(function (ref, i) {
            refCell.appendChild(h('div', { class: 'ntsd-copy', title: 'Click to copy', onclick: function () { copyText(ref); setProg('Copied ' + ref); } }, ref, (i === 0 && r.refs.length > 1) ? h('span', { class: 'ntsd-multi', title: 'This AWB has more than one reference_nr' }, 'multiple') : null));
          });
        } else {
          refCell.appendChild(document.createTextNode('-'));
          var note = r.state === 'notfound' ? (r.err || 'not found') : r.state === 'noref' ? 'rows found but reference_nr is empty' : r.state === 'error' ? r.err : r.state === 'unchecked' ? 'not checked' : '';
          if (note) refCell.appendChild(h('div', { class: 'ntsd-sub' }, note));
        }
        tr.appendChild(refCell);
        var phCell = h('td', { class: 'ntsd-ph' });
        if (r.state === 'pending') phCell.appendChild(document.createTextNode('...'));
        else if (r.phones.length) r.phones.forEach(function (pn) {
          var info = phoneInfo(pn), pd = phoneDisplay(pn);
          phCell.appendChild(h('div', null, h('span', { class: 'ntsd-copy', title: 'Click to copy (paste in the sheet as 01064257955)', onclick: function () { copyText("'" + phoneLocal(pn)); setProg('Copied phone number - paste and the sheet shows 01064257955'); } }, pd), h('div', { class: 'ntsd-pk ntsd-pk-' + info.kind, title: info.title }, info.label)));
        });
        else { phCell.appendChild(document.createTextNode('-')); phCell.title = r.pnote || 'Phone numbers are not saved in the browser - press Track all to load them'; if (r.pnote) phCell.appendChild(h('div', { class: 'ntsd-sub' }, r.pnote)); }
        tr.appendChild(phCell);
        tr.appendChild(h('td', { class: 'ntsd-c-hide' }, r.carrier || '-'));
        tr.appendChild(h('td', { class: 'ntsd-c-hide' }, r.service || '-'));
        tr.appendChild(h('td', null, r.status || '-'));
        tr.appendChild(h('td', null, r.scan || '-', r.loc ? h('div', { class: 'ntsd-sub' }, r.loc) : null));
        tr.appendChild(h('td', { class: 'ntsd-c-hide' }, r.ts ? h('div', null, fmtLocal(r.ts), h('span', { class: 'ntsd-ago', title: 'Time since the last scan' }, ago(r.ts) + ' ago')) : '-'));
        tr.appendChild(h('td', null, h('button', { class: 'ntsd-re', title: 'Re-check', disabled: running ? 'disabled' : false, onclick: function () { if (!running) runKeys([r.key]); } }, '\u21bb')));
        frag.appendChild(tr);
      });
      ui.tbody.appendChild(frag);
      ui.btnTrack.disabled = running; ui.btnClear.disabled = running;
    } catch (e) { err('render', e); }
  }

  function tableRows() { // one array of cells per row, same content as the copied table (the phone column uses the sheet shape 01064257955)
    var rows = [['AWB', 'Client Reference', 'Reference nr', 'Phone number', 'Phone check', 'Carrier', 'Service type', 'Status', 'Last scan', 'Location', 'Last scan time', 'Ago', 'Rows', 'Result']];
    allRows().filter(rowVisible).forEach(function (r) {
      rows.push([r.awb, r.cref.join(' | '), refsText(r, ' | '), r.phones.map(function (pn) { return phoneLocal(pn); }).join(' | '), r.phones.map(function (pn) { return phoneInfo(pn).label; }).join(' | '), r.carrier, r.service, r.status, r.scan, r.loc, r.ts ? fmtLocal(r.ts) : '', r.ts ? ago(r.ts) : '', r.n || '', (LABEL[r.state] || r.state) + (r.dup ? ' (added twice)' : '')]
        .map(function (x) { return String(x == null ? '' : x).replace(/[\t\r\n]+/g, ' '); }));
    });
    return rows;
  }
  function toTSV() { // plain-text flavor: the phone gets a leading apostrophe so any sheet keeps 01064257955 as text (the sheet hides the apostrophe)
    return tableRows().map(function (cells, i) {
      if (i && cells[3]) { cells = cells.slice(); cells[3] = "'" + cells[3]; }
      return cells.join('\t');
    }).join('\n');
  }


  function applyOpen(o) {
    if (!card || !ui) return;
    card.classList.toggle('ntsd-open', o);
    ui.chev.textContent = o ? '\u25be' : '\u25b8';
    ui.head.setAttribute('aria-expanded', o ? 'true' : 'false');
  }
  function toggleOpen() {
    var o = !(card && card.classList.contains('ntsd-open'));
    applyOpen(o);
    try { localStorage.setItem(OPEN_KEY, o ? '1' : '0'); } catch (e) {}
  }

  function build() {
    var ta = h('textarea', { placeholder: 'Paste AWBs (PH...) or CR numbers (CR02N02M...) here: one per line or separated by comma / space / ; / |', spellcheck: 'false' });
    ta.value = taValue;
    ta.addEventListener('input', function () { taValue = ta.value; persist(); });
    var btnTrack = h('button', { class: 'ntsd-b ntsd-p', type: 'button', onclick: trackAll }, 'Track all');
    var btnCopy = h('button', { class: 'ntsd-b', type: 'button', title: 'Paste in Excel or Google Sheets with Ctrl+V: the phone stays 01064257955 as text (the sheet hides the leading apostrophe of the phone cells)', onclick: function () { copyText(toTSV()); setProg('Table copied - the phone is pasted as 01064257955' + (activeFilter ? ' - filtered: ' + filterName() : '')); } }, 'Copy table');
    var btnClear = h('button', { class: 'ntsd-b', type: 'button', onclick: clearAll }, 'Clear');
    var prog = h('div', { class: 'ntsd-prog' });
    var counts = h('div', { class: 'ntsd-counts' });
    var tbody = h('tbody');
    var table = h('table', { class: 'ntsd-t' },
      h('thead', null, h('tr', null, h('th', null, 'AWB'), h('th', null, 'Client Reference'), h('th', null, 'Reference nr'), h('th', null, 'Phone number'), h('th', { class: 'ntsd-c-hide' }, 'Carrier'), h('th', { class: 'ntsd-c-hide' }, 'Service type'), h('th', null, 'Status'), h('th', null, 'Last scan'), h('th', { class: 'ntsd-c-hide' }, 'Last event'), h('th', null, ''))),
      tbody);
    var chev = h('span', { class: 'ntsd-chev' }, '\u25b8');
    var sum = h('span', { class: 'ntsd-sum' });
    var head = h('div', { class: 'ntsd-head', role: 'button', tabindex: '0', title: 'Show / hide the tracker', onclick: toggleOpen,
      onkeydown: function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); toggleOpen(); } } },
      chev, h('span', { class: 'ntsd-title' }, 'TPL bulk tracker (AWB \u2192 reference_nr)'), sum);
    var body = h('div', { class: 'ntsd-body' }, ta, h('div', { class: 'ntsd-btns' }, btnTrack, btnCopy, btnClear), prog, counts, h('div', { class: 'ntsd-wrap' }, table));
    var el = h('div', { id: CARD_ID }, head, body);
    ui = { head: head, chev: chev, sum: sum, ta: ta, btnTrack: btnTrack, btnCopy: btnCopy, btnClear: btnClear, prog: prog, counts: counts, tbody: tbody };
    return el;
  }

  /* ---------------- running the lookups ---------------- */
  function displayOf(key) {
    var v = byKey && byKey[key];
    return v != null ? v : key;
  }
  async function runKeys(keys) {
    if (running) return;
    running = true;
    // a duplicated AWB is looked up once, but every pasted line keeps its own row
    var uniq = [], qseen = {}, keyIdx = {};
    keys.forEach(function (k) { pending[k] = 1; if (!qseen[k]) { qseen[k] = 1; keyIdx[k] = uniq.length; uniq.push(k); } });
    ctx = { uniq: uniq, keyIdx: keyIdx, chunks: {}, prefetched: {}, legMemo: {} };
    render();
    var t0 = now();
    if (!batch.checked && uniq.length > 1) { // once: does this report answer several refs in one request?
      try { await probeBatch(uniq); } catch (e) { err('probe', e); }
    }
    var q = uniq.slice(), tries = {}, inflight = 0, limit = CONC_START, okStreak = 0, backoffUntil = 0, hits = 0, stop = false; // own copy: ctx.uniq keeps the batch chunks stable
    var out = { n: 0, errs: 0, rate: false, auth: false };
    await new Promise(function (resolve) {
      function pump() {
        if (stop || !q.length) { if (inflight === 0) resolve(); return; }
        var wait = backoffUntil - now();
        if (wait > 0) { setTimeout(pump, wait + 5); return; }
        while (inflight < limit && q.length) launch(q.shift());
      }
      async function launch(k) {
        inflight++;
        var awb = displayOf(k);
        var r = await lookup(awb, k, keyIdx[k]);
        inflight--;
        if (r.rate) { // rate limited: the AWB is retried, never dropped; one backoff per wave, give up after 6 waves in a row
          q.unshift(k);
          if (now() >= backoffUntil) {
            hits++; okStreak = 0; limit = Math.max(CONC_MIN, Math.floor(limit / 2));
            backoffUntil = now() + Math.min(1200 * Math.pow(2, hits - 1), 8000);
            if (hits >= 6) { stop = true; out.rate = true; }
          }
          pump(); return;
        }
        hits = 0;
        if (r.auth) { stop = true; out.auth = true; }
        if (r.json) {
          try { results[k] = summarize(r.json, awb); if (r.via && r.via.length) results[k].via = r.via; if (r.note) results[k].err = r.note; results[k].phones = r.phones || []; if (r.pnote) results[k].pnote = r.pnote; }
          catch (e) { out.errs++; err(e); results[k] = { awb: awb, state: 'error', err: 'unexpected response', refs: [], at: Date.now() }; }
        } else if (r.error && !r.auth && (tries[k] = (tries[k] || 0) + 1) < 2) {
          q.push(k); // one retry for a transient failure (timeout / network)
          pump(); return;
        } else {
          out.errs++;
          results[k] = { awb: awb, state: 'error', err: r.error || 'failed', refs: [], at: Date.now() };
        }
        out.n++;
        delete pending[k];
        okStreak++; if (okStreak >= CONC_UP && limit < CONC_MAX) { limit++; okStreak = 0; }
        setProg('Looking up ' + out.n + '/' + keys.length + ': ' + awb);
        scheduleRender();
        pump();
      }
      pump();
    });
    keys.forEach(function (k) {
      if (pending[k]) {
        results[k] = { awb: displayOf(k), state: 'error', err: out.auth ? 'session expired - refresh the page / log in again' : 'skipped (rate limited) - press Track all again', refs: [], at: Date.now() };
        delete pending[k];
      }
    });
    running = false;
    ctx = null;
    render(); persist();
    var notes = [];
    if (out.errs) notes.push(out.errs + ' errors');
    if (out.rate) notes.push('rate limited (429)');
    if (out.auth) notes.push('session expired');
    setProg('Done: ' + keys.length + ' AWBs in ' + ((now() - t0) / 1000).toFixed(1) + 's' + (notes.length ? ' (' + notes.join('; ') + ')' : ''));
  }
  function trackAll() {
    try {
      if (running) return;
      taValue = ui.ta.value;
      var list = parseAwbs(taValue);
      if (!list.length) { setProg('Paste at least one AWB first'); return; }
      var skipped = 0;
      if (list.length > MAX_AWBS) { skipped = list.length - MAX_AWBS; list = list.slice(0, MAX_AWBS); }
      currentList = list; activeFilter = null;
      rebuildIndex();
      persist();
      if (skipped) setProg('Only the first ' + MAX_AWBS + ' AWBs are checked (' + skipped + ' skipped)');
      runKeys(list.map(function (x) { return x.key; }));
    } catch (e) { err(e); }
  }
  function clearAll() {
    if (running) return;
    results = {}; currentList = []; taValue = ''; activeFilter = null; byKey = Object.create(null); phoneCache = Object.create(null);
    if (ui) ui.ta.value = '';
    try { localStorage.removeItem(LS_KEY); } catch (e) {}
    setProg('Cleared'); render();
  }

  /* ---------------- mounting (the Control app is a single-page app) ---------------- */
  function titleEl() {
    var hs = document.querySelectorAll('h1,h2,h3,h4,h5,h6');
    for (var i = 0; i < hs.length; i++) { if (hs[i].textContent.trim().toLowerCase() === PAGE_CODE) return hs[i]; }
    return null;
  }
  function inputEl() { // the "3PL reference number?" box is unique to this report
    var ins = document.querySelectorAll('input');
    for (var i = 0; i < ins.length; i++) { if (/3PL reference number/i.test(ins[i].getAttribute('placeholder') || '')) return ins[i]; }
    return null;
  }
  function urlMatch() {
    var p = location.pathname.replace(/\/+$/, '').split('/');
    return p[p.length - 1] === PAGE_CODE && p.indexOf('reports') >= 0;
  }
  function removeCard() {
    var olds = document.querySelectorAll('#' + CARD_ID);
    for (var i = 0; i < olds.length; i++) olds[i].remove();
    card = null; ui = null;
  }
  function mount(titleNode, inputNode) {
    removeCard();
    if (!document.getElementById(STYLE_ID)) { var st = h('style', { id: STYLE_ID }); st.textContent = CSS; document.head.appendChild(st); }
    card = build();
    if (titleNode && titleNode.parentElement && titleNode.parentElement.parentElement) {
      var row = titleNode.parentElement; // back arrow + report name row
      row.parentElement.insertBefore(card, row.nextSibling);
    } else if (inputNode) {
      var anchor = inputNode.closest('.MuiPaper-root') || inputNode.closest('form') || inputNode.parentElement;
      if (!anchor || !anchor.parentElement) { card = null; ui = null; return; }
      anchor.parentElement.insertBefore(card, anchor);
    } else { card = null; ui = null; return; }
    applyOpen(readOpen());
    render();
  }
  function ensure() {
    try {
      var t = titleEl(), inp = inputEl();
      var onPage = !!t || !!inp || urlMatch();
      if (!onPage) { if (card) removeCard(); return; }
      if (!t && !inp) return; // URL says so but the page has not drawn yet
      if (card && card.isConnected && ui) return;
      mount(t, inp);
    } catch (e) { err('ensure', e); }
  }
  var ensureTimer = null;
  function schedEnsure() { clearTimeout(ensureTimer); ensureTimer = setTimeout(ensure, 200); }

  try {
    restore();
    var mo = new MutationObserver(function () { if (!card || !card.isConnected) schedEnsure(); });
    mo.observe(document.body, { childList: true, subtree: true });
    ['pushState', 'replaceState'].forEach(function (m) {
      var o = history[m];
      history[m] = function () { var r = o.apply(this, arguments); schedEnsure(); return r; };
    });
    window.addEventListener('popstate', schedEnsure);
    setInterval(ensure, 1500);
    ensure();
    log('ready');
  } catch (e) { err('init failed', e); }
})();
