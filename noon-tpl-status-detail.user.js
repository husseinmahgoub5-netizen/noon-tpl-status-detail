// ==UserScript==
// @name         noon TPL Status Detail - bulk AWB to reference_nr
// @namespace    hussein.noon.tools
// @version      2.0.0
// @description  Paste many AWBs (or CR numbers) on the tpl_status_detail report and get the 3PL reference_nr of each one (plus client reference, customer phone with an Egyptian / not Egyptian check, carrier, status and last scan) in one table. Fast: a whole batch of AWBs per report request and the phones fetched in parallel.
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
  var LS_KEY = 'noonTplTracker.v2';     // what this version saves
  var LS_KEY_V1 = 'noonTplTracker.v1';  // a 1.x save, read once so nothing is lost
  var OPEN_KEY = 'noonTplTracker.open';
  var API = '/_svc/express-api-v1/control/report/tpl_status_detail'; // the endpoint the report page itself calls: GET ?noon_reference=<awb> or ?noon_reference=<awb>,<awb>,...
  var CREQ_API = '/_svc/express-api-v1/control/search/creq-leg';     // the Control header search: POST {creq_nr} for a CR number, POST {client_ref} for the customer phone
  var CR_RE = /^CR\d{2}N\d{2}M\d+$/i;                               // CR02N02M10266366565: not accepted by the TPL report, it needs the Client Reference (RPK-...)

  /* ---- speed knobs ---- */
  var MAX_AWBS = 5000;
  var REQ_TIMEOUT_MS = 15000;
  var BATCH_START = 10, BATCH_MIN = 2, BATCH_MAX = 30; // AWBs per report request: doubles while batches come back fast, halves when they get slow
  var BATCH_CONC = 3;                                 // report requests in flight (each one carries a whole batch)
  var SINGLE_CONC = 8;                                // report requests in flight when the report refuses a list (one AWB each)
  var LEG_START = 8, LEG_MIN = 2, LEG_MAX = 16;       // creq-leg requests in flight (CR numbers + phones), adaptive
  var PHONE_CACHE_MS = 10 * 60 * 1000;                // a client reference's phone is asked once and reused for 10 minutes
  var SAVE_EVERY_BATCHES = 12;                        // partial results are saved while a long run is going on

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
  var results = {};         // key -> compact result
  var currentList = [];     // [{key, awb}] in the order pasted
  var displayMap = {};      // key -> the text the user pasted (O(1) instead of a scan of the whole list per AWB)
  var pending = {};         // key -> the report lookup is still running
  var phonePending = {};    // key -> only the phone is still running
  var taValue = '';
  var activeFilter = null;  // null | 'found' | 'multi' | 'noref' | 'notfound' | 'error' | 'nonegy' | 'phoneunclear'
  var running = false;
  var card = null, ui = null;
  var origFetch = null;
  var learned = {};         // x-facility / n-hub / x-locale / x-platform copied from the page's own requests
  var HDRS = { 'x-facility': 1, 'n-hub': 1, 'x-locale': 1, 'x-platform': 1 };
  var learn = { mode: null, idField: null }; // 'comma' | 'multi' | 'single' | null: how the report answers a list of AWBs, and the row field that carries the AWB
  var phoneCache = {};      // client_ref (lower case) -> {phones, note, at} - customer phones are never written to the browser storage
  var EMPTY = [];
  var rowEls = {}, rowSigs = {}; // drawn rows, reused so a tick only rebuilds the rows that changed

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

  function currentHub() { // the facility picked in the page header, e.g. CAI-G5
    var c = document.querySelectorAll('[role="combobox"]');
    for (var i = 0; i < c.length; i++) { var t = (c[i].textContent || '').trim(); if (/^[A-Z]{2,4}-[A-Z0-9]+$/.test(t)) return t; }
    return '';
  }

  /* ---------------- talking to the report ---------------- */
  function rowsOf(json) {
    if (!json) return EMPTY;
    if (Array.isArray(json.rows)) return json.rows;
    if (Array.isArray(json)) return json;
    return EMPTY;
  }
  function reportUrl(refs, mode) {
    var parts = [], i;
    if (mode === 'multi') { // one parameter per AWB
      for (i = 0; i < refs.length; i++) parts.push('noon_reference=' + encodeURIComponent(refs[i]));
      return API + '?' + parts.join('&');
    }
    for (i = 0; i < refs.length; i++) parts.push(encodeURIComponent(refs[i]));
    return API + '?noon_reference=' + parts.join(','); // one request for a whole list (the same trick the CIR report's job_refs box uses)
  }
  async function fetchReport(refs, mode) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var headers = { 'accept': '*/*', 'content-type': 'application/json' };
    var fac = currentHub() || learned['x-facility'];
    if (fac) headers['x-facility'] = fac;
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, REQ_TIMEOUT_MS);
    try {
      var res = await origFetch.call(window, reportUrl(refs, mode), { method: 'GET', headers: headers, credentials: 'same-origin', priority: 'high', signal: ctl ? ctl.signal : undefined });
      if (res.status === 429) return { rate: true };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'HTTP ' + res.status };
      if (!res.ok) return { error: 'HTTP ' + res.status };
      return { json: await res.json() };
    } catch (e) { return { error: e && e.name === 'AbortError' ? 'timeout' : String((e && e.message) || e) }; }
    finally { clearTimeout(to); }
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
      var res = await origFetch.call(window, CREQ_API, { method: 'POST', headers: headers, body: JSON.stringify(body), credentials: 'same-origin', signal: ctl ? ctl.signal : undefined });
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
  function phoneInfo(raw) {
    var s = String(raw == null ? '' : raw).replace(/[\u0660-\u0669]/g, function (c) { return String(c.charCodeAt(0) - 0x0660); }).replace(/[\u06f0-\u06f9]/g, function (c) { return String(c.charCodeAt(0) - 0x06f0); }).trim();
    var intl = /^(\+|00)/.test(s), d = s.replace(/\D/g, '');
    if (/^00/.test(s)) d = d.replace(/^00/, '');
    var bad = { kind: 'unclear', label: 'Check format', title: 'Cannot tell the country from this number' };
    if (!d) return bad;
    if (intl) {
      if (d.indexOf('20') === 0) return egyOk(d.slice(2), '+20') || { kind: 'unclear', label: 'Check format', title: '+20 number with an unexpected prefix or length' };
      return foreignOf(d);
    }
    if (d.length === 12 && d.indexOf('20') === 0 && EG_MOBILE.test(d.slice(2))) return egyOk(d.slice(2), 'country code 20 without +');
    if (d.charAt(0) === '0') return egyOk(d.slice(1), 'local format') || bad;
    if (EG_MOBILE.test(d)) return { kind: 'egy', label: 'Egyptian', title: 'Egyptian mobile number (written without the leading 0)' };
    if (d.length >= 11 && CC[d.slice(0, 3)]) return foreignOf(d);
    return bad;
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

  /* ---------------- one batched answer -> one row per AWB ---------------- */
  var ID_HINT = ['noon_reference', 'noon_ref', 'awb', 'waybill', 'tracking_nr', 'tracking_number', 'shipment_nr', 'task_ref', 'client_reference_nr'];
  function idFieldOf(rows, set) { // the row field that repeats the value we asked for (the AWB, or the client reference)
    var counts = {}, i, f;
    for (i = 0; i < rows.length; i++) {
      var row = rows[i];
      if (!row || typeof row !== 'object') continue;
      for (f in row) {
        var v = row[f];
        if (typeof v !== 'string' || v.length < 4) continue;
        if (set[v.trim().toLowerCase()]) counts[f] = (counts[f] || 0) + 1;
      }
    }
    var best = null, bestN = 0, bestRank = ID_HINT.length + 1;
    for (f in counts) {
      var n = counts[f], rank = ID_HINT.indexOf(f);
      if (rank < 0) rank = ID_HINT.length;
      if (n > bestN || (n === bestN && rank < bestRank)) { best = f; bestN = n; bestRank = rank; }
    }
    if (best) learn.idField = best;
    return best;
  }
  function splitRows(rows, set) { // group one batched answer by the AWB it belongs to
    var field = idFieldOf(rows, set) || learn.idField, byRef = {}, mapped = 0;
    if (field && rows.length) {
      for (var i = 0; i < rows.length; i++) {
        var v = rows[i] && rows[i][field];
        if (v == null) continue;
        var k = String(v).trim().toLowerCase();
        if (!set[k]) continue;
        if (!byRef[k]) { byRef[k] = []; mapped++; }
        byRef[k].push(rows[i]);
      }
    }
    return { byRef: byRef, mapped: mapped, field: field };
  }

  function summarize(rows, awb) {
    rows = rows || EMPTY;
    var r = { awb: awb, at: Date.now(), n: rows.length, refs: [], cref: [], carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, state: 'notfound' };
    if (!rows.length) return r;
    var latest = null, latestTs = -1;
    for (var i = 0; i < rows.length; i++) {
      var x = rows[i] || {};
      var ref = str(x.reference_nr);
      if (ref && r.refs.indexOf(ref) < 0) r.refs.push(ref);
      var cref = str(x.client_reference_nr);
      if (cref && r.cref.indexOf(cref) < 0) r.cref.push(cref);
      var ts = parseUtc(x.event_timestamp) || parseLocal(x.scanTime);
      if (ts > latestTs) { latestTs = ts; latest = x; }
    }
    var first = rows[0] || {};
    latest = latest || first;
    r.carrier = str(latest.carrier || first.carrier);
    r.service = str(latest.service_type || first.service_type);
    r.status = str(latest.status || first.status);
    r.scan = str(latest.scanType || latest.carrier_status);
    r.loc = str(latest.scanNetworkName);
    r.ts = latestTs > 0 ? latestTs : 0;
    r.state = r.refs.length > 1 ? 'multi' : (r.refs.length === 1 ? 'found' : 'noref');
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
      try {
        localStorage.setItem(LS_KEY, JSON.stringify({ v: 2, text: taValue, results: compactResults(), learn: { mode: learn.mode === 'single' ? null : learn.mode, idField: learn.idField }, savedAt: Date.now() }));
      } catch (e) { err('save failed', e); }
    }, 250);
  }
  function restore() {
    try {
      var o = null, raw2 = localStorage.getItem(LS_KEY);
      if (raw2) o = JSON.parse(raw2);
      if (o && o.v === 2) {
        taValue = o.text || '';
        results = o.results || {};
        if (o.learn) { learn.mode = o.learn.mode || null; learn.idField = o.learn.idField || null; }
      } else {
        var raw1 = localStorage.getItem(LS_KEY_V1); // a save made by 1.x
        if (raw1) { var o1 = JSON.parse(raw1); if (o1 && o1.v === 1) { taValue = o1.text || ''; results = o1.results || {}; } }
      }
      setList(parseAwbs(taValue));
    } catch (e) { err('restore failed', e); }
  }
  function readOpen() { try { return localStorage.getItem(OPEN_KEY) === '1'; } catch (e) { return false; } }

  /* ---------------- rows ---------------- */
  var LABEL = { found: 'Found', multi: 'Multiple refs', noref: 'No reference', notfound: 'Not found', error: 'Error' };
  var COLOR = { found: '#d6f5d6', multi: '#ffd0cb', noref: '#fff4bf', notfound: '#eceef2', error: '#ffdbe5' };
  var ORDER = ['found', 'multi', 'noref', 'notfound', 'error'];

  function displayOf(key) { var v = displayMap[key]; return v == null ? key : v; }
  function setList(list) {
    currentList = list; displayMap = {}; rowEls = {}; rowSigs = {};
    for (var i = 0; i < list.length; i++) { if (displayMap[list[i].key] == null) displayMap[list[i].key] = list[i].awb; }
  }
  var kindCache = {}, kindN = 0;
  function phoneInfoCached(p) {
    var k = String(p), c = kindCache[k];
    if (!c) { c = kindCache[k] = phoneInfo(k); if (++kindN > 5000) { kindCache = {}; kindN = 0; } }
    return c;
  }
  function kindsOf(phones) {
    if (!phones || !phones.length) return EMPTY;
    var out = [];
    for (var i = 0; i < phones.length; i++) out.push(phoneInfoCached(phones[i]).kind);
    return out;
  }
  function allRows() {
    var out = [], i, it, r, row;
    for (i = 0; i < currentList.length; i++) {
      it = currentList[i]; r = results[it.key];
      row = { idx: i, key: it.key, awb: it.awb, state: 'unchecked', refs: EMPTY, via: EMPTY, cref: EMPTY, phones: EMPTY, pnote: '', carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, n: 0, err: '', kinds: EMPTY, phonePending: false };
      if (pending[it.key]) row.state = 'pending';
      else if (r) {
        row.state = r.state || 'error';
        row.refs = r.refs || EMPTY;
        row.via = r.via || EMPTY;
        row.cref = (r.via && r.via.length) ? r.via : (r.cref || EMPTY);
        row.phones = r.phones || EMPTY;
        row.pnote = r.pnote || '';
        row.carrier = r.carrier || ''; row.service = r.service || '';
        row.status = r.status || ''; row.scan = r.scan || ''; row.loc = r.loc || '';
        row.ts = r.ts || 0; row.n = r.n || 0; row.err = r.err || '';
        row.kinds = kindsOf(row.phones);
      }
      row.phonePending = !pending[it.key] && !!phonePending[it.key];
      out.push(row);
    }
    return out;
  }
  function rowVisible(r) {
    if (!activeFilter) return true;
    if (activeFilter === 'nonegy') return r.kinds.indexOf('foreign') >= 0;
    if (activeFilter === 'phoneunclear') return r.kinds.indexOf('unclear') >= 0;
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
  function scheduleRender() { // drawing is incremental now, so the table can follow a run closely
    if (renderTimer) return;
    var delay = currentList.length > 800 ? 150 : 60;
    renderTimer = setTimeout(function () { renderTimer = null; render(); }, delay);
  }

  function rowSig(r) {
    return r.state + '\u0001' + r.refs.join(',') + '\u0001' + r.cref.join(',') + '\u0001' + r.phones.join(',') + '\u0001' + r.pnote + '\u0001' +
      r.carrier + '\u0001' + r.service + '\u0001' + r.status + '\u0001' + r.scan + '\u0001' + r.loc + '\u0001' + r.ts + '\u0001' + r.err + '\u0001' +
      (r.phonePending ? 'p' : '') + (running ? 'r' : '') + r.key + '\u0001' + r.awb;
  }
  function copyHandler(text) { return function () { copyText(text); setProg('Copied ' + text); }; }
  function buildRow(r) {
    var bg = r.state === 'found' ? '' : (COLOR[r.state] ? 'background:' + COLOR[r.state] : '');
    var tr = h('tr', { style: bg });
    tr.appendChild(h('td', { class: 'ntsd-copy', title: 'Click to copy', onclick: copyHandler(r.awb) }, r.awb));
    var crCell = h('td');
    if (r.state === 'pending') crCell.appendChild(document.createTextNode('...'));
    else if (r.cref.length) {
      for (var i = 0; i < r.cref.length; i++) {
        crCell.appendChild(h('div', { class: 'ntsd-copy', title: r.via.length ? 'Client Reference found in creq-leg for the CR number - click to copy' : 'Client reference returned by the report - click to copy', onclick: copyHandler(r.cref[i]) }, r.cref[i]));
      }
    } else crCell.appendChild(document.createTextNode('-'));
    tr.appendChild(crCell);
    var refCell = h('td');
    if (r.state === 'pending') refCell.appendChild(document.createTextNode('...'));
    else if (r.refs.length) {
      for (var j = 0; j < r.refs.length; j++) {
        refCell.appendChild(h('div', { class: 'ntsd-copy', title: 'Click to copy', onclick: copyHandler(r.refs[j]) }, r.refs[j],
          (j === 0 && r.refs.length > 1) ? h('span', { class: 'ntsd-multi', title: 'This AWB has more than one reference_nr' }, 'multiple') : null));
      }
    } else {
      refCell.appendChild(document.createTextNode('-'));
      var note = r.state === 'notfound' ? (r.err || 'not found') : r.state === 'noref' ? 'rows found but reference_nr is empty' : r.state === 'error' ? r.err : r.state === 'unchecked' ? 'not checked' : '';
      if (note) refCell.appendChild(h('div', { class: 'ntsd-sub' }, note));
    }
    tr.appendChild(refCell);
    var phCell = h('td', { class: 'ntsd-ph' });
    if (r.state === 'pending' || r.phonePending) phCell.appendChild(document.createTextNode('...'));
    else if (r.phones.length) {
      for (var p = 0; p < r.phones.length; p++) {
        var info = phoneInfoCached(r.phones[p]), pd = phoneDisplay(r.phones[p]);
        phCell.appendChild(h('div', null,
          h('span', {
            class: 'ntsd-copy', title: 'Click to copy (paste in the sheet as 01064257955)',
            onclick: (function (v) { return function () { copyText("'" + phoneLocal(v)); setProg('Copied phone number - paste and the sheet shows 01064257955'); }; })(r.phones[p])
          }, pd),
          h('div', { class: 'ntsd-pk ntsd-pk-' + info.kind, title: info.title }, info.label)));
      }
    } else {
      phCell.appendChild(document.createTextNode('-'));
      phCell.title = r.pnote || 'Phone numbers are not saved in the browser - press Track all to load them';
      if (r.pnote) phCell.appendChild(h('div', { class: 'ntsd-sub' }, r.pnote));
    }
    tr.appendChild(phCell);
    tr.appendChild(h('td', { class: 'ntsd-c-hide' }, r.carrier || '-'));
    tr.appendChild(h('td', { class: 'ntsd-c-hide' }, r.service || '-'));
    tr.appendChild(h('td', null, r.status || '-'));
    tr.appendChild(h('td', null, r.scan || '-', r.loc ? h('div', { class: 'ntsd-sub' }, r.loc) : null));
    tr.appendChild(h('td', { class: 'ntsd-c-hide' }, r.ts ? h('div', null, fmtLocal(r.ts), h('span', { class: 'ntsd-ago', title: 'Time since the last scan' }, ago(r.ts) + ' ago')) : '-'));
    tr.appendChild(h('td', null, h('button', { class: 'ntsd-re', title: 'Re-check', disabled: running ? 'disabled' : false, onclick: function () { if (!running) runKeys([r.key]); } }, '\u21bb')));
    return tr;
  }
  function renderRows(shown, total) {
    var tbody = ui.tbody, frag = document.createDocumentFragment(), i, r, tr, sig;
    for (i = 0; i < shown.length; i++) {
      r = shown[i]; sig = rowSig(r); tr = rowEls[r.idx];
      if (!tr || rowSigs[r.idx] !== sig) { tr = buildRow(r); rowEls[r.idx] = tr; rowSigs[r.idx] = sig; }
      frag.appendChild(tr); // takes the row out of the table, it goes back in the same order below
    }
    while (tbody.firstChild) tbody.removeChild(tbody.firstChild); // rows that are filtered out or belong to an older list
    tbody.appendChild(frag);
    if (!shown.length && total) tbody.appendChild(h('tr', { class: 'ntsd-empty' }, h('td', { colspan: '10' }, 'No rows match this filter')));
  }
  function render() {
    if (!ui) return;
    try {
      var rows = allRows(), i, r, kd;
      var counts = {}, shown = [];
      for (i = 0; i < ORDER.length; i++) counts[ORDER[i]] = 0;
      var nonEgy = 0, unclearPh = 0;
      for (i = 0; i < rows.length; i++) {
        r = rows[i];
        if (counts[r.state] != null) counts[r.state]++;
        kd = r.kinds;
        if (kd.length) { if (kd.indexOf('foreign') >= 0) nonEgy++; if (kd.indexOf('unclear') >= 0) unclearPh++; }
        if (rowVisible(r)) shown.push(r);
      }
      ui.sum.textContent = rows.length ? (activeFilter ? shown.length + ' of ' + rows.length + ' AWBs \u00b7 ' + filterName() : rows.length + ' AWBs') + (running ? ' \u00b7 running...' : '') : '';
      ui.counts.textContent = '';
      ui.counts.appendChild(chip('Total', null, rows.length, 'background:#eef0f7', 'Show all'));
      for (i = 0; i < ORDER.length; i++) {
        var s = ORDER[i];
        ui.counts.appendChild(chip(LABEL[s], s, counts[s], 'background:' + COLOR[s] + (s === 'multi' ? ';color:#a4160c' : '')));
      }
      ui.counts.appendChild(chip('Not Egyptian phone', 'nonegy', nonEgy, 'background:#ffd0cb;color:#a4160c', 'Customer phone is not an Egyptian number - click to filter'));
      ui.counts.appendChild(chip('Phone unclear', 'phoneunclear', unclearPh, 'background:#fff4bf', 'Phone format could not be classified - click to filter'));
      renderRows(shown, rows.length);
      ui.btnTrack.disabled = running; ui.btnClear.disabled = running;
    } catch (e) { err('render', e); }
  }

  function tableRows() { // one array of cells per row, same content as the copied table (the phone column uses the sheet shape 01064257955)
    var rows = [['AWB', 'Client Reference', 'Reference nr', 'Phone number', 'Phone check', 'Carrier', 'Service type', 'Status', 'Last scan', 'Location', 'Last scan time', 'Ago', 'Rows', 'Result']];
    allRows().filter(rowVisible).forEach(function (r) {
      rows.push([r.awb, r.cref.join(' | '), refsText(r, ' | '), r.phones.map(function (pn) { return phoneLocal(pn); }).join(' | '), r.phones.map(function (pn) { return phoneInfo(pn).label; }).join(' | '), r.carrier, r.service, r.status, r.scan, r.loc, r.ts ? fmtLocal(r.ts) : '', r.ts ? ago(r.ts) : '', r.n || '', LABEL[r.state] || r.state]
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


  function refsColumn() { // one line per AWB, in the order pasted (always every AWB, ignores the filter) - paste next to the AWB list
    return allRows().map(function (r) { return refsText(r, ' | '); }).join('\n');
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
    var btnRefs = h('button', { class: 'ntsd-b', type: 'button', title: 'Copies only the reference_nr column, one line per AWB in the order you pasted them', onclick: function () { copyText(refsColumn()); setProg('reference_nr column copied (' + currentList.length + ' lines, same order as the AWB list)'); } }, 'Copy reference_nr');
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
    var body = h('div', { class: 'ntsd-body' }, ta, h('div', { class: 'ntsd-btns' }, btnTrack, btnCopy, btnRefs, btnClear), prog, counts, h('div', { class: 'ntsd-wrap' }, table));
    var el = h('div', { id: CARD_ID }, head, body);
    ui = { head: head, chev: chev, sum: sum, ta: ta, btnTrack: btnTrack, btnCopy: btnCopy, btnClear: btnClear, prog: prog, counts: counts, tbody: tbody };
    return el;
  }

  /* ---------------- running the lookups ---------------- */
  function errResult(awb, msg) {
    return { awb: awb, at: Date.now(), n: 0, refs: [], cref: [], carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, state: 'error', err: msg };
  }
  function runPool(items, worker, cfg) { // adaptive pool: halves on 429, creeps back up on success
    cfg = cfg || {};
    var min = cfg.min || 1, max = cfg.max || 8, limit = cfg.start || 4;
    var q = items.slice(), inflight = 0, streak = 0, backoff = 0, hits = 0, stopped = false;
    var res = { rate: false, auth: false, done: 0 };
    return new Promise(function (resolve) {
      function pump() {
        if (stopped || !q.length) { if (inflight === 0) resolve(res); return; }
        var w = backoff - now();
        if (w > 0) { setTimeout(pump, w + 5); return; }
        while (inflight < limit && q.length) launch(q.shift());
      }
      function launch(item) {
        inflight++;
        Promise.resolve().then(function () { return worker(item); }).then(function (r) {
          inflight--;
          if (r && r.rate) {
            q.unshift(item);
            if (now() >= backoff) {
              hits++; streak = 0;
              limit = Math.max(min, Math.floor(limit / 2));
              backoff = now() + Math.min(1200 * Math.pow(2, hits - 1), 8000);
              if (hits >= 6) { res.rate = true; stopped = true; }
            }
            pump(); return;
          }
          hits = 0; streak++; res.done++;
          if (streak >= 8 && limit < max) { limit++; streak = 0; }
          if (r && r.auth) res.auth = true;
          pump();
        }, function (e) { inflight--; res.done++; err(e); pump(); });
      }
      pump();
    });
  }

  async function runKeys(keys) {
    if (running) return;
    running = true;
    var t0 = now(), i, j, k;
    var uniq = [], qs = {};
    for (i = 0; i < keys.length; i++) { k = keys[i]; pending[k] = 1; if (!qs[k]) { qs[k] = 1; uniq.push(k); } }
    var stats = { n: 0, errs: 0, rate: false, auth: false, queries: 0, batches: 0, phones: 0, total: uniq.length };
    var stop = { run: false };
    render();
    try {
    /* ---- progress ---- */
    function progress() {
      var left = stats.total - stats.n, el = (now() - t0) / 1000, eta = '';
      if (stats.n > 0 && left > 0) { var s = Math.round(el / stats.n * left); eta = ' \u00b7 ~' + (s >= 90 ? Math.round(s / 60) + 'm' : s + 's') + ' left'; }
      setProg('Looking up ' + stats.n + '/' + stats.total + ' \u00b7 ' + stats.queries + ' request' + (stats.queries === 1 ? '' : 's') + (stats.phones ? ' \u00b7 ' + stats.phones + ' phone' + (stats.phones === 1 ? '' : 's') : '') + eta);
    }
    function doneKey(key) { // called once per key, on the step that finishes it
      delete pending[key]; delete phonePending[key];
      stats.n++;
      scheduleRender();
    }

    /* ---- phones: one creq-leg request per client reference, in parallel with the report batches ---- */
    var ph = { q: [], inflight: 0, limit: LEG_START, streak: 0, backoff: 0, hits: 0, open: true, stop: false, idle: null, byRef: {} };
    function applyPhone(job, phones, note) {
      if (job.ck) delete ph.byRef[job.ck];
      for (var n = 0; n < job.keys.length; n++) {
        var key = job.keys[n], r = results[key];
        if (r) { r.phones = phones || EMPTY; r.pnote = note || ''; }
        doneKey(key);
      }
    }
    function pumpPhone() {
      if (ph.stop && ph.q.length) {
        var job; while ((job = ph.q.shift())) applyPhone(job, EMPTY, 'phone lookup skipped (rate limited) - press Track all again');
      }
      if (!ph.q.length) {
        if (ph.inflight === 0 && !ph.open && ph.idle) { var fin = ph.idle; ph.idle = null; fin(); }
        return;
      }
      if (ph.inflight >= ph.limit) return;
      var w = ph.backoff - now();
      if (w > 0) { setTimeout(pumpPhone, w + 5); return; }
      while (ph.inflight < ph.limit && ph.q.length) launchPhone(ph.q.shift());
    }
    function launchPhone(job) {
      ph.inflight++;
      phoneJob(job).then(function (r) {
        ph.inflight--;
        if (r && r.rate) {
          ph.q.unshift(job);
          if (now() >= ph.backoff) {
            ph.hits++; ph.streak = 0;
            ph.limit = Math.max(LEG_MIN, Math.floor(ph.limit / 2));
            ph.backoff = now() + Math.min(1200 * Math.pow(2, ph.hits - 1), 8000);
            if (ph.hits >= 6) { ph.stop = true; stats.rate = true; }
          }
          setTimeout(pumpPhone, 20); return;
        }
        ph.hits = 0; ph.streak++;
        if (ph.streak >= 8 && ph.limit < LEG_MAX) { ph.limit++; ph.streak = 0; }
        pumpPhone();
      }, function (e) { ph.inflight--; err(e); applyPhone(job, EMPTY, 'phone lookup failed'); pumpPhone(); });
    }
    async function phoneJob(job) {
      var ck = String(job.cref).toLowerCase(), c = phoneCache[ck];
      if (c && Date.now() - c.at < PHONE_CACHE_MS) { applyPhone(job, c.phones, c.note); return {}; }
      var sr = await creqSearch({ client_ref: job.cref });
      if (sr.rate) return { rate: true };
      if (sr.auth) { stats.auth = true; applyPhone(job, EMPTY, 'session expired - refresh the page / log in again'); return { auth: true }; }
      if (sr.list) {
        var phones = phonesFrom(sr.list);
        var note = phones.length ? '' : (sr.list.length ? 'no customer phone in creq-leg' : 'no result in creq-leg');
        phoneCache[ck] = { phones: phones, note: note, at: Date.now() };
        if (phones.length) stats.phones++;
        applyPhone(job, phones, note);
        return {};
      }
      applyPhone(job, EMPTY, 'phone lookup failed: ' + (sr.error || ''));
      return {};
    }
    function addPhone(cref, key) {
      var ck = String(cref).toLowerCase(), c0 = phoneCache[ck];
      if (c0 && Date.now() - c0.at < PHONE_CACHE_MS) { applyPhone({ keys: [key], cref: cref }, c0.phones, c0.note); return; }
      phonePending[key] = 1;
      var job = ph.byRef[ck];
      if (job) { if (job.keys.indexOf(key) < 0) job.keys.push(key); return; } // the same client reference is already on its way
      job = { cref: cref, ck: ck, keys: [key] };
      ph.byRef[ck] = job;
      ph.q.push(job);
      pumpPhone();
    }

    /* ---- report: one request for a whole batch of AWBs ---- */
    var rl = { until: 0, hits: 0 };
    async function call(refs, mode) {
      var tries = 0, again = 0, res = null;
      while (tries < 4) {
        var w = rl.until - now();
        if (w > 0) await sleep(w + 5);
        res = await fetchReport(refs, mode);
        stats.queries++;
        if (res && res.rate) { // rate limited: back off, then ask again (the batch is never dropped)
          tries++; rl.hits++;
          if (rl.hits >= 6) { stats.rate = true; stop.run = true; return res; }
          rl.until = now() + Math.min(1200 * Math.pow(2, Math.min(rl.hits, 4) - 1), 8000);
          continue;
        }
        rl.hits = 0;
        if (res && res.error && !/^HTTP 4/.test(res.error) && again < 1) { again++; await sleep(250); continue; } // one retry for a timeout / a 5xx
        return res;
      }
      return res;
    }
    function setMode(m) { learn.mode = m; persist(); }
    function applyReport(item, rows) {
      for (var n = 0; n < item.keys.length; n++) {
        var key = item.keys[n], awb = displayOf(key), c;
        try { c = summarize(rows, awb); } catch (e) { err(e); c = errResult(awb, 'unexpected response'); stats.errs++; }
        if (item.via && item.via.length) c.via = item.via;
        if (item.note && !c.err) c.err = item.note;
        results[key] = c;
        delete pending[key];
        if (item.phoneKnown) { // a CR number: creq-leg already answered, the phone came with it
          c.phones = item.phones || EMPTY;
          if (!c.phones.length && item.phoneNote) c.pnote = item.phoneNote;
          doneKey(key);
        } else {
          addPhone((c.cref && c.cref[0]) || item.refs[0], key);
        }
      }
    }
    function failGroup(g, msg) {
      for (var n = 0; n < g.length; n++) {
        for (var m = 0; m < g[n].keys.length; m++) {
          var key = g[n].keys[m];
          results[key] = errResult(displayOf(key), msg);
          stats.errs++;
          doneKey(key);
        }
      }
    }

    var mainQ = [], verifyQ = [];
    async function runGroup(g) {
      if (stop.run) { failGroup(g, stats.auth ? 'session expired - refresh the page / log in again' : 'skipped (rate limited) - press Track all again'); return; }
      var refs = [], set = {}, i, j, item, lk;
      for (i = 0; i < g.length; i++) {
        var all = g[i].refs.concat(g[i].extra || EMPTY);
        for (j = 0; j < all.length; j++) { lk = all[j].toLowerCase(); if (!set[lk]) { set[lk] = 1; refs.push(all[j]); } }
      }
      if (learn.mode === 'single') { // the report refuses a list: every value on its own request
        if (g.length > 1) { for (i = 0; i < g.length; i++) verifyQ.push(g[i]); return; }
        if (refs.length > 1) { refs = [refs[0]]; set = {}; set[refs[0].toLowerCase()] = 1; }
      }
      var multi = refs.length > 1;
      var res = await call(refs, learn.mode === 'multi' ? 'multi' : 'comma');
      if (!res || res.rate) { failGroup(g, 'rate limited - press Track all again'); return; }
      if (res.auth) { stats.auth = true; stop.run = true; failGroup(g, 'session expired - refresh the page / log in again'); return; }
      if (res.error) { failGroup(g, res.error); return; }
      var sp = splitRows(rowsOf(res.json), set);
      if (multi && !learn.mode) { // first list request of this browser: does the report accept a list at all?
        if (!sp.mapped) {
          var res2 = await call(refs, 'multi');
          if (res2 && !res2.rate && !res2.auth && !res2.error) {
            var sp2 = splitRows(rowsOf(res2.json), set);
            if (sp2.mapped) { setMode('multi'); sp = sp2; }
          }
          if (!learn.mode) setMode('single');
        } else setMode('comma');
      }
      stats.batches++;
      var missing = [];
      for (i = 0; i < g.length; i++) {
        item = g[i];
        var list = item.refs.concat(item.extra || EMPTY), rs = null;
        for (j = 0; j < list.length; j++) {
          var rr = sp.byRef[list[j].toLowerCase()];
          if (rr && rr.length) rs = rs ? rs.concat(rr) : rr;
        }
        if (rs && rs.length) applyReport(item, rs); else missing.push(item);
      }
      if (missing.length) {
        if (!multi) { for (i = 0; i < missing.length; i++) applyReport(missing[i], EMPTY); } // one value, no rows: it is really not there
        else { for (i = 0; i < missing.length; i++) verifyQ.push(missing[i]); }               // a list answer can be capped by the server: confirm one by one
      }
      progress();
      if (stats.batches % SAVE_EVERY_BATCHES === 0) { render(); persist(); }
      scheduleRender();
    }

    /* ---- CR numbers need the client reference first (creq-leg), then the same batched report ---- */
    async function resolveCr(key, crMap) {
      var awb = displayOf(key);
      var sr = await creqSearch({ creq_nr: awb });
      if (sr.rate) return { rate: true };
      if (sr.auth) { stats.auth = true; results[key] = errResult(awb, 'session expired - refresh the page / log in again'); doneKey(key); return { auth: true }; }
      if (!sr.list) { stats.errs++; results[key] = errResult(awb, sr.error || 'creq-leg failed'); doneKey(key); return {}; }
      var refs = clientRefsFrom(sr.list), phones = phonesFrom(sr.list);
      if (!refs.length) {
        var r0 = summarize(EMPTY, awb);
        r0.phones = phones;
        r0.err = sr.list.length ? 'creq-leg returned no client reference for this CR' : 'no result in creq-leg for this CR';
        results[key] = r0;
        doneKey(key);
        return {};
      }
      var it = crMap[refs[0].toLowerCase()];
      if (!it) {
        it = crMap[refs[0].toLowerCase()] = {
          refs: [refs[0]], extra: [], keys: [], phones: phones, via: refs, phoneKnown: true,
          phoneNote: phones.length ? '' : (sr.list.length ? 'no customer phone in creq-leg' : 'no result in creq-leg')
        };
      }
      if (it.keys.indexOf(key) < 0) it.keys.push(key);
      for (var n = 1; n < Math.min(refs.length, 3); n++) { if (it.extra.indexOf(refs[n]) < 0) it.extra.push(refs[n]); }
      return {};
    }

    var crKeys = [], plainKeys = [];
    for (i = 0; i < uniq.length; i++) { if (CR_RE.test(displayOf(uniq[i]))) crKeys.push(uniq[i]); else plainKeys.push(uniq[i]); }
    for (i = 0; i < plainKeys.length; i++) mainQ.push({ refs: [displayOf(plainKeys[i])], keys: [plainKeys[i]] });
    if (crKeys.length) {
      setProg('Resolving ' + crKeys.length + ' CR number' + (crKeys.length === 1 ? '' : 's') + '...');
      var crMap = {};
      await runPool(crKeys, function (key) { return resolveCr(key, crMap); }, { start: LEG_START, min: LEG_MIN, max: LEG_MAX });
      for (var ck in crMap) mainQ.push(crMap[ck]);
    }

    /* ---- the waves: several batches at the same time, the size adapts to how fast they come back ---- */
    var batchSize = learn.mode === 'single' ? 1 : BATCH_START;
    while (!stop.run && (mainQ.length || verifyQ.length)) {
      var conc = learn.mode === 'single' ? SINGLE_CONC : BATCH_CONC;
      var vlim = mainQ.length ? conc : Math.max(conc, 8); // the one-by-one checks at the end can run wider, they are tiny requests
      var wave = [], t1 = now();
      while (wave.length < conc && mainQ.length) {
        if (learn.mode === 'single') wave.push([mainQ.shift()]);
        else wave.push(mainQ.splice(0, Math.max(BATCH_MIN, batchSize)));
      }
      while (wave.length < vlim && verifyQ.length) wave.push([verifyQ.shift()]);
      if (!wave.length) break;
      await Promise.all(wave.map(runGroup));
      var dt = now() - t1;
      if (learn.mode !== 'single' && !stop.run) {
        if (dt < 1200) batchSize = Math.min(BATCH_MAX, batchSize * 2);
        else if (dt > 3500) batchSize = Math.max(BATCH_MIN, Math.floor(batchSize / 2));
      }
    }

    /* ---- let the running phone lookups finish ---- */
    ph.open = false;
    await new Promise(function (resolve) { ph.idle = resolve; pumpPhone(); });

    for (i = 0; i < uniq.length; i++) {
      k = uniq[i];
      if (pending[k] || phonePending[k]) {
        results[k] = errResult(displayOf(k), stats.auth ? 'session expired - refresh the page / log in again' : 'skipped (rate limited) - press Track all again');
        delete pending[k]; delete phonePending[k];
      }
    }
    var notes = [];
    if (stats.errs) notes.push(stats.errs + ' errors');
    if (stats.rate) notes.push('rate limited (429)');
    if (stats.auth) notes.push('session expired');
    setProg('Done: ' + uniq.length + ' AWB' + (uniq.length === 1 ? '' : 's') + ' in ' + ((now() - t0) / 1000).toFixed(1) + 's \u00b7 ' +
      stats.queries + ' report request' + (stats.queries === 1 ? '' : 's') + ' \u00b7 ' + stats.phones + ' phone' + (stats.phones === 1 ? '' : 's') +
      (notes.length ? ' (' + notes.join('; ') + ')' : ''));
    } catch (ex) {
      err('run failed', ex);
      for (i = 0; i < uniq.length; i++) { delete pending[uniq[i]]; delete phonePending[uniq[i]]; }
      setProg('Lookup stopped: ' + ((ex && ex.message) || ex) + ' - press Track all again');
    } finally {
      running = false;
      render(); persist();
    }
  }

  function trackAll() {
    try {
      if (running) return;
      taValue = ui.ta.value;
      var list = parseAwbs(taValue);
      if (!list.length) { setProg('Paste at least one AWB first'); return; }
      var skipped = 0;
      if (list.length > MAX_AWBS) { skipped = list.length - MAX_AWBS; list = list.slice(0, MAX_AWBS); }
      setList(list); activeFilter = null;
      persist();
      if (skipped) setProg('Only the first ' + MAX_AWBS + ' AWBs are checked (' + skipped + ' skipped)');
      runKeys(list.map(function (x) { return x.key; }));
    } catch (e) { err(e); }
  }
  function clearAll() {
    if (running) return;
    results = {}; currentList = []; displayMap = {}; taValue = ''; activeFilter = null; phoneCache = {};
    rowEls = {}; rowSigs = {}; kindCache = {}; kindN = 0;
    if (ui) ui.ta.value = '';
    try { localStorage.removeItem(LS_KEY); localStorage.removeItem(LS_KEY_V1); } catch (e) {}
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
