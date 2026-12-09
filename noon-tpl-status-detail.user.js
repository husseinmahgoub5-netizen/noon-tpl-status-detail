// ==UserScript==
// @name         noon TPL Status Detail - bulk AWB to reference_nr
// @namespace    hussein.noon.tools
// @version      2.0.0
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
  var LS_TEXT_KEY = 'noonTplTracker.text.v1';
  var OPEN_KEY = 'noonTplTracker.open';

  var API = '/_svc/express-api-v1/control/report/tpl_status_detail'; // GET ?noon_reference=<awb>
  var CREQ_API = '/_svc/express-api-v1/control/search/creq-leg';     // POST {creq_nr} or {client_ref}
  var CR_RE = /^CR\d{2}N\d{2}M\d+$/i;
  var NOT_FOUND_RE = /unable to find|not found|no shipment found|does not exist/i;

  var REPORT_BATCH_START = 4, REPORT_BATCH_MIN = 1, REPORT_BATCH_MAX = 8;
  var REPORT_SINGLE_START = 8, REPORT_SINGLE_MIN = 1, REPORT_SINGLE_MAX = 20;
  var LEG_START = 8, LEG_MIN = 1, LEG_MAX = 20;
  var MAX_AWBS = 5000;
  var REQ_TIMEOUT_MS = 15000;
  var BATCH_BASE_SIZE = 20;
  var BATCH_MAX_SIZE = 30;
  var BATCH_MAX_URL_LEN = 1800;
  var HUB_TTL_MS = 2000;
  var FRESH_TTL_MS = 60 * 1000;
  var VIRT_THRESHOLD = 150;
  var VIRT_OVERSCAN_PX = 520;

  var LABEL = { found: 'Found', multi: 'Duplicated refs', noref: 'No reference', notfound: 'Not found', error: 'Error' };
  var COLOR = { found: '#d6f5d6', multi: '#ffd0cb', noref: '#fff4bf', notfound: '#eceef2', error: '#ffdbe5' };
  var ORDER = ['found', 'multi', 'noref', 'notfound']; // no Error chip: failed lookups appear on their own rows + Retry failed button

  function log() { try { console.log.apply(console, [TAG].concat([].slice.call(arguments))); } catch (e) {} }
  function err() { try { console.error.apply(console, [TAG].concat([].slice.call(arguments))); } catch (e) {} }
  function now() { return performance.now(); }
  function sleep(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }
  function pad2(n) { return (n < 10 ? '0' : '') + n; }
  function str(v) { return v == null ? '' : String(v).trim(); }

  /* ---------------- time helpers ---------------- */
  var RE_ISO_TZ = /(z|[+-]\d{2}:?\d{2})$/i;
  function fmtLocal(ts) {
    var d = new Date(ts), hr = d.getHours();
    return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()) + ' ' +
      pad2(hr % 12 || 12) + ':' + pad2(d.getMinutes()) + ' ' + (hr >= 12 ? 'PM' : 'AM');
  }
  function parseUtc(v) { // event_timestamp is UTC without a timezone suffix
    if (!v) return 0;
    if (typeof v === 'number') return v < 1e12 ? v * 1000 : v;
    var s = String(v).trim();
    if (!s) return 0;
    if (s.length >= 19 && s.charCodeAt(4) === 45 && s.charCodeAt(7) === 45 && s.charCodeAt(10) === 32) {
      s = s.slice(0, 10) + 'T' + s.slice(11);
    } else if (/^\d{4}-\d{2}-\d{2} /.test(s)) {
      s = s.replace(' ', 'T');
    }
    if (!RE_ISO_TZ.test(s)) s += 'Z';
    var t = Date.parse(s);
    return isNaN(t) ? 0 : t;
  }
  function parseLocal(v) { // scanTime is local (Cairo) time
    if (!v) return 0;
    if (typeof v === 'number') return v < 1e12 ? v * 1000 : v;
    var s = String(v).trim();
    if (!s) return 0;
    if (s.length >= 19 && s.charCodeAt(10) === 32) s = s.slice(0, 10) + 'T' + s.slice(11);
    else s = s.replace(' ', 'T');
    var t = Date.parse(s);
    return isNaN(t) ? 0 : t;
  }
  function parseRetryAfter(hdr) {
    if (!hdr) return 0;
    var s = String(hdr).trim();
    if (/^\d+(\.\d+)?$/.test(s)) return Math.ceil(parseFloat(s) * 1000);
    var dt = Date.parse(s);
    return isNaN(dt) ? 0 : Math.max(0, dt - Date.now());
  }
  function ago(ts, nowMs) {
    if (!ts) return '';
    var mins = Math.floor(Math.max(0, (nowMs || Date.now()) - ts) / 60000);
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
    var parts = String(text || '').split(/[\s,;|]+/);
    for (var i = 0; i < parts.length; i++) {
      var tok = parts[i].replace(/^["']+|["']+$/g, '');
      if (!tok) continue;
      out.push({ key: tok.toLowerCase(), awb: tok });
    }
    return out;
  }

  /* ---------------- state ---------------- */
  var results = Object.create(null); // key -> compact result (phones kept in memory only, never persisted)
  var currentList = [];              // [{key, awb}] in the order pasted
  var byKey = Object.create(null);   // key -> display awb
  var dupCounts = Object.create(null); // key -> occurrences in currentList
  var dataVersion = 1;
  var cachedRows = null, cachedRowsVer = 0, cachedSummary = null;

  var taValue = '';
  var activeFilter = null; // null | 'found' | 'multi' | 'noref' | 'notfound' | 'nonegy' | 'phoneunclear'
  var running = false;
  var pendingReport = Object.create(null);
  var pendingPhone = Object.create(null);
  var card = null, ui = null;
  var origFetch = null;
  var learned = Object.create(null);
  var HDRS = { 'x-facility': 1, 'n-hub': 1, 'x-locale': 1, 'x-platform': 1 };

  function bumpData() { dataVersion++; }
  function rebuildIndex() {
    byKey = Object.create(null);
    dupCounts = Object.create(null);
    for (var i = 0; i < currentList.length; i++) {
      var it = currentList[i], k = it.key;
      if (byKey[k] == null) byKey[k] = it.awb;
      dupCounts[k] = (dupCounts[k] || 0) + 1;
    }
    bumpData();
  }
  function displayOf(key) {
    var v = byKey[key];
    return v != null ? v : key;
  }

  /* ---------------- learn the x-facility / hub headers the page itself sends ---------------- */
  function learnOne(k, v) {
    k = String(k).toLowerCase();
    if (HDRS[k] && v != null && v !== '') learned[k] = String(v);
  }
  function learnFrom(hd) {
    try {
      if (!hd) return;
      if (typeof hd.forEach === 'function' && !Array.isArray(hd)) hd.forEach(function (v, k) { learnOne(k, v); });
      else if (Array.isArray(hd)) { for (var i = 0; i < hd.length; i++) if (hd[i]) learnOne(hd[i][0], hd[i][1]); }
      else { var ks = Object.keys(hd); for (var j = 0; j < ks.length; j++) learnOne(ks[j], hd[ks[j]]); }
    } catch (e) {}
  }
  try {
    origFetch = window.fetch;
    if (typeof origFetch === 'function') {
      window.fetch = function (input, init) {
        try {
          var u = typeof input === 'string' ? input : (input && input.url ? input.url : '');
          if (!u || u.charCodeAt(0) === 47 || u.indexOf(location.origin) === 0) {
            if (input && input.headers) learnFrom(input.headers);
            if (init && init.headers) learnFrom(init.headers);
          }
        } catch (e) {}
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
  function currentHub() {
    var t = Date.now();
    if (t - hubCache.t < HUB_TTL_MS) return hubCache.v;
    var v = '';
    var c = document.querySelectorAll('[role="combobox"]');
    for (var i = 0; i < c.length; i++) {
      var x = (c[i].textContent || '').trim();
      if (/^[A-Z]{2,4}-[A-Z0-9]+$/.test(x)) { v = x; break; }
    }
    hubCache = { v: v, t: t };
    return v;
  }

  /* ---------------- low-level API callers ---------------- */
  function reportHeaders() {
    var headers = { 'accept': '*/*', 'content-type': 'application/json' };
    var fac = currentHub() || learned['x-facility'];
    if (fac) headers['x-facility'] = fac;
    return headers;
  }
  function creqHeaders() {
    var headers = {
      'accept': '*/*',
      'content-type': 'application/json',
      'x-locale': learned['x-locale'] || 'uae-en',
      'x-platform': learned['x-platform'] || 'web'
    };
    var hub = currentHub() || learned['n-hub'];
    if (hub) headers['n-hub'] = hub;
    return headers;
  }
  function rowsOf(json) {
    return json && Array.isArray(json.rows) ? json.rows : (Array.isArray(json) ? json : []);
  }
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
    var t0 = now();
    try {
      var res = await origFetch.call(window, API + '?noon_reference=' + encodeURIComponent(awb), {
        method: 'GET', headers: reportHeaders(), credentials: 'same-origin', priority: 'high', signal: ctl ? ctl.signal : undefined
      });
      if (res.status === 429) return { rate: true, retryAfterMs: parseRetryAfter(res.headers && res.headers.get('retry-after')) };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'HTTP ' + res.status };
      if (!res.ok) {
        if (res.status === 400) {
          var nf = await notFoundBody(res);
          if (nf) { nf.ms = now() - t0; return nf; }
        }
        return { error: 'HTTP ' + res.status, status: res.status };
      }
      return { json: await res.json(), ms: now() - t0 };
    } catch (e) {
      return { error: e && e.name === 'AbortError' ? 'timeout' : String((e && e.message) || e), transient: true };
    } finally {
      clearTimeout(to);
    }
  }
  function reportUrl(refs, style) {
    if (style === 'comma') return API + '?noon_reference=' + encodeURIComponent(refs.join(','));
    var parts = new Array(refs.length);
    for (var i = 0; i < refs.length; i++) parts[i] = 'noon_reference=' + encodeURIComponent(refs[i]);
    return API + '?' + parts.join('&');
  }
  async function fetchMany(refs, style) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, REQ_TIMEOUT_MS);
    var t0 = now();
    try {
      var res = await origFetch.call(window, reportUrl(refs, style), {
        method: 'GET', headers: reportHeaders(), credentials: 'same-origin', priority: 'high', signal: ctl ? ctl.signal : undefined
      });
      if (res.status === 429) return { rate: true, retryAfterMs: parseRetryAfter(res.headers && res.headers.get('retry-after')) };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'HTTP ' + res.status };
      if (!res.ok) return { error: 'HTTP ' + res.status, status: res.status };
      return { json: await res.json(), ms: now() - t0 };
    } catch (e) {
      return { error: e && e.name === 'AbortError' ? 'timeout' : String((e && e.message) || e), transient: true };
    } finally {
      clearTimeout(to);
    }
  }
  async function creqSearch(body, priority) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, REQ_TIMEOUT_MS);
    var t0 = now();
    try {
      var res = await origFetch.call(window, CREQ_API, {
        method: 'POST', headers: creqHeaders(), body: JSON.stringify(body),
        credentials: 'same-origin', priority: priority || 'auto', signal: ctl ? ctl.signal : undefined
      });
      if (res.status === 429) return { rate: true, retryAfterMs: parseRetryAfter(res.headers && res.headers.get('retry-after')) };
      if (res.status === 401 || res.status === 403) return { auth: true, error: 'creq-leg HTTP ' + res.status };
      if (!res.ok) return { error: 'creq-leg HTTP ' + res.status, status: res.status };
      var json = await res.json();
      return { list: (json && Array.isArray(json.rows)) ? json.rows : [], ms: now() - t0 };
    } catch (e) {
      return { error: e && e.name === 'AbortError' ? 'creq-leg timeout' : String((e && e.message) || e), transient: true };
    } finally {
      clearTimeout(to);
    }
  }

  /* ---------------- verified batch capability probing ---------------- */
  var batch = { checked: false, field: null, style: null, size: BATCH_BASE_SIZE };
  function groupRows(json, field) {
    var rows = rowsOf(json), map = Object.create(null);
    for (var i = 0; i < rows.length; i++) {
      var v = str(rows[i] && rows[i][field]);
      if (!v) return null;
      var k = v.toLowerCase();
      var bucket = map[k];
      if (!bucket) map[k] = [rows[i]];
      else bucket.push(rows[i]);
    }
    return map;
  }
  function rowSig(x) {
    var o = {}, ks = Object.keys(x || {}).sort();
    for (var i = 0; i < ks.length; i++) {
      var v = x[ks[i]];
      o[ks[i]] = (v && typeof v === 'object') ? JSON.stringify(v) : v;
    }
    return JSON.stringify(o);
  }
  function sameRows(a, b) {
    if (!a || !b || a.length !== b.length) return false;
    var sa = new Array(a.length), sb = new Array(b.length);
    for (var i = 0; i < a.length; i++) { sa[i] = rowSig(a[i]); sb[i] = rowSig(b[i]); }
    sa.sort(); sb.sort();
    for (var j = 0; j < sa.length; j++) if (sa[j] !== sb[j]) return false;
    return true;
  }
  function attributionFields(rowsA, a, rowsB, b) {
    var aLow = a.toLowerCase(), bLow = b.toLowerCase();
    var out = [], first = rowsA[0] || {};
    var ks = Object.keys(first);
    for (var i = 0; i < ks.length; i++) {
      var f = ks[i], ok = true;
      for (var ia = 0; ia < rowsA.length; ia++) {
        if (str(rowsA[ia] && rowsA[ia][f]).toLowerCase() !== aLow) { ok = false; break; }
      }
      if (!ok) continue;
      for (var ib = 0; ib < rowsB.length; ib++) {
        if (str(rowsB[ib] && rowsB[ib][f]).toLowerCase() !== bLow) { ok = false; break; }
      }
      if (ok) out.push(f);
    }
    out.sort(function (x, y) { return (/noon_reference/i.test(y) ? 1 : 0) - (/noon_reference/i.test(x) ? 1 : 0); });
    return out;
  }
  // Probes at most 4 non-CR AWBs (in parallel pairs) until 2 have rows, then tests each list style ONCE.
  // Every single-AWB response fetched during probing is preserved in prefetched so zero work is wasted.
  async function probeBatch(awbKeys, prefetched, stats, runState) {
    var found = [];
    var cursor = 0;
    while (found.length < 2 && cursor < awbKeys.length && cursor < 4) {
      var pair = awbKeys.slice(cursor, Math.min(cursor + 2, awbKeys.length, 4));
      cursor += pair.length;
      var resList = await Promise.all(pair.map(function (k) { return fetchOne(displayOf(k)); }));
      for (var i = 0; i < pair.length; i++) {
        var pk = pair[i], r = resList[i];
        stats.reportSingleReqs++;
        if (r.auth) { runState.auth = true; return; }
        if (r.rate) { stats.reportRateEvents++; return; } // decide on a later run
        prefetched[pk] = r;
        if (r.json && rowsOf(r.json).length) found.push({ key: pk, awb: displayOf(pk), rows: rowsOf(r.json) });
      }
    }
    if (found.length < 2) return; // not enough non-empty shipments to verify yet
    var a = found[0], b = found[1];
    var fields = attributionFields(a.rows, a.awb, b.rows, b.awb);
    if (!fields.length) { batch.checked = true; return; }

    var styles = ['repeat', 'comma'];
    for (var si = 0; si < styles.length; si++) {
      var pr = await fetchMany([a.awb, b.awb], styles[si]);
      stats.reportProbeReqs++;
      if (pr.auth) { runState.auth = true; return; }
      if (pr.rate) { stats.reportRateEvents++; return; }
      if (!pr.json) continue;
      for (var fi = 0; fi < fields.length && fi < 3; fi++) {
        var map = groupRows(pr.json, fields[fi]);
        if (map && sameRows(map[a.key], a.rows) && sameRows(map[b.key], b.rows)) {
          batch.field = fields[fi];
          batch.style = styles[si];
          batch.size = BATCH_BASE_SIZE;
          batch.checked = true;
          log('report accepts a list (' + styles[si] + ' on ' + fields[fi] + ')');
          return;
        }
      }
    }
    batch.checked = true; // verified: report does not accept a list; stay on single requests
  }

  /* ---------------- creq-leg extraction & phone check (memoized display + local) ---------------- */
  function clientRefsFrom(list) {
    var refs = [];
    for (var i = 0; i < list.length; i++) {
      var x = list[i];
      var c1 = str(x && x.creq && x.creq.client_ref);
      if (c1 && refs.indexOf(c1) < 0) refs.push(c1);
      var c2 = str(x && x.creq_leg && x.creq_leg.client_ref);
      if (c2 && refs.indexOf(c2) < 0) refs.push(c2);
    }
    return refs;
  }
  function phonesFrom(list) {
    var out = [];
    for (var i = 0; i < list.length; i++) {
      var x = list[i], creq = (x && x.creq) || {}, leg = (x && x.creq_leg) || {};
      var addrs = [creq.addr_src, creq.addr_dst, leg.addr];
      for (var j = 0; j < 3; j++) {
        var a = addrs[j];
        if (!a || typeof a !== 'object') continue;
        if (a.customer_type && String(a.customer_type).toLowerCase() !== 'person') continue;
        var p = str(a.phone || a.customer_phone || a.giver_phone);
        if (p && out.indexOf(p) < 0) out.push(p);
      }
    }
    return out;
  }

  var CC = { '966': 'SA', '971': 'AE', '965': 'KW', '974': 'QA', '973': 'BH', '968': 'OM', '962': 'JO', '961': 'LB', '970': 'PS', '964': 'IQ', '963': 'SY', '967': 'YE', '249': 'SD', '218': 'LY', '212': 'MA', '213': 'DZ', '216': 'TN', '251': 'ET', '254': 'KE', '234': 'NG', '880': 'BD', '977': 'NP', '98': 'IR', '93': 'AF', '90': 'TR', '91': 'IN', '92': 'PK', '94': 'LK', '86': 'CN', '81': 'JP', '82': 'KR', '63': 'PH', '61': 'AU', '49': 'DE', '44': 'UK', '39': 'IT', '34': 'ES', '33': 'FR', '27': 'ZA', '7': 'RU', '1': 'US/CA' };
  var EG_MOBILE = /^1[0125]\d{8}$/, EG_LAND = /^[2-9]\d{7,8}$/;
  var RE_ARABIC_DIGITS = /[\u0660-\u0669\u06f0-\u06f9]/g;
  var phoneCache = Object.create(null);
  var phoneCacheSize = 0;

  function normPhoneDigits(raw) {
    return String(raw == null ? '' : raw).replace(RE_ARABIC_DIGITS, function (c) {
      var code = c.charCodeAt(0);
      return String(code >= 0x06f0 ? code - 0x06f0 : code - 0x0660);
    }).trim();
  }
  function egyOk(nat, how) {
    if (EG_MOBILE.test(nat)) return { kind: 'egy', label: 'Egyptian', title: 'Egyptian mobile number (' + how + ')' };
    if (EG_LAND.test(nat)) return { kind: 'egy', label: 'Egyptian (landline)', title: 'Egyptian landline (' + how + ')' };
    return null;
  }
  function foreignOf(d) {
    for (var n = 3; n >= 1; n--) {
      var c = d.slice(0, n);
      if (CC[c]) return { kind: 'foreign', label: 'Not Egyptian (+' + c + ' ' + CC[c] + ')', title: 'Country code +' + c + ' (' + CC[c] + ')' };
    }
    return { kind: 'foreign', label: 'Not Egyptian (+' + d.slice(0, 3) + ')', title: 'Country code +' + d.slice(0, 3) };
  }
  function phoneInfo(raw) {
    var key = raw == null ? '' : String(raw);
    var cached = phoneCache[key];
    if (cached) return cached;
    var s = normPhoneDigits(key);
    if (s !== key && phoneCache[s]) {
      phoneCache[key] = phoneCache[s];
      phoneCacheSize++;
      return phoneCache[s];
    }
    var intl = /^(\+|00)/.test(s);
    var d = s.replace(/\D/g, '');
    if (/^00/.test(s)) d = d.replace(/^00/, '');
    var bad = { kind: 'unclear', label: 'Check format', title: 'Cannot tell the country from this number' };
    var out;
    if (!d) out = bad;
    else if (intl) {
      if (d.indexOf('20') === 0) out = egyOk(d.slice(2), '+20') || { kind: 'unclear', label: 'Check format', title: '+20 number with an unexpected prefix or length' };
      else out = foreignOf(d);
    } else if (d.length === 12 && d.indexOf('20') === 0 && EG_MOBILE.test(d.slice(2))) {
      out = egyOk(d.slice(2), 'country code 20 without +');
    } else if (d.charAt(0) === '0') {
      out = egyOk(d.slice(1), 'local format') || bad;
    } else if (EG_MOBILE.test(d)) {
      out = { kind: 'egy', label: 'Egyptian', title: 'Egyptian mobile number (written without the leading 0)' };
    } else if (d.length >= 11 && CC[d.slice(0, 3)]) {
      out = foreignOf(d);
    } else {
      out = bad;
    }

    var trimmed = key.trim();
    var display = trimmed, local = trimmed;
    if (out.kind === 'egy' && trimmed) {
      var d2 = d;
      if (d2.indexOf('20') === 0) d2 = d2.slice(2);
      else if (d2.charAt(0) === '0') d2 = d2.slice(1);
      if (d2.length > 2) {
        display = '+20-' + d2.slice(0, 2) + '-' + d2.slice(2);
        local = '0' + d2;
      }
    }
    var entry = { kind: out.kind, label: out.label, title: out.title, display: display, local: local };
    if (phoneCacheSize > 12000) { phoneCache = Object.create(null); phoneCacheSize = 0; }
    phoneCache[s] = entry;
    phoneCache[key] = entry;
    phoneCacheSize++;
    return entry;
  }

  function summarize(json, awb) {
    var rows = rowsOf(json);
    var r = { awb: awb, at: Date.now(), n: rows.length, refs: [], cref: [], carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, state: 'notfound' };
    if (!rows.length) return r;
    var latest = null, latestTs = -1;
    var refSeen = null, crefSeen = null;
    for (var i = 0; i < rows.length; i++) {
      var x = rows[i];
      var ref = str(x.reference_nr);
      if (ref) {
        if (r.refs.length < 4) {
          if (r.refs.indexOf(ref) < 0) r.refs.push(ref);
        } else {
          if (!refSeen) { refSeen = new Set(r.refs); }
          if (!refSeen.has(ref)) { refSeen.add(ref); r.refs.push(ref); }
        }
      }
      var cref = str(x.client_reference_nr);
      if (cref) {
        if (r.cref.length < 4) {
          if (r.cref.indexOf(cref) < 0) r.cref.push(cref);
        } else {
          if (!crefSeen) { crefSeen = new Set(r.cref); }
          if (!crefSeen.has(cref)) { crefSeen.add(cref); r.cref.push(cref); }
        }
      }
      var ts = parseUtc(x.event_timestamp) || parseLocal(x.scanTime);
      if (ts > latestTs) { latestTs = ts; latest = x; }
    }
    latest = latest || rows[0];
    r.carrier = str(latest.carrier || rows[0].carrier);
    r.service = str(latest.service_type || rows[0].service_type);
    r.status = str(latest.status || rows[0].status);
    r.scan = str(latest.scanType || latest.carrier_status);
    r.loc = str(latest.scanNetworkName);
    r.ts = latestTs > 0 ? latestTs : 0;
    r.state = r.refs.length ? 'found' : 'noref';
    return r;
  }

  /* ---------------- persistence (compact v2 tuples + separate textarea key; phones NEVER saved) ---------------- */
  var saveSnapTimer = null, saveTextTimer = null;
  function persistText() {
    clearTimeout(saveTextTimer);
    saveTextTimer = setTimeout(function () {
      try { localStorage.setItem(LS_TEXT_KEY, taValue); } catch (e) {}
    }, 200);
  }
  function compactResultsV2() {
    // customer phone numbers (phones, pnote) are intentionally NOT written to browser storage
    var out = Object.create(null);
    var ks = Object.keys(results);
    for (var i = 0; i < ks.length; i++) {
      var k = ks[i], e = results[k];
      if (!e) continue;
      out[k] = [
        e.awb || '',
        e.at ? Math.floor(e.at / 1000) : 0,
        e.n || 0,
        e.refs || [],
        e.cref || [],
        e.via || [],
        e.carrier || '',
        e.service || '',
        e.status || '',
        e.scan || '',
        e.loc || '',
        e.ts || 0,
        e.state || 'error',
        e.err || ''
      ];
    }
    return out;
  }
  function persistResults(immediate) {
    clearTimeout(saveSnapTimer);
    var write = function () {
      try {
        var payload = JSON.stringify({ v: 2, r: compactResultsV2(), savedAt: Date.now() });
        localStorage.setItem(LS_KEY, payload);
        localStorage.setItem(LS_TEXT_KEY, taValue);
        return payload.length;
      } catch (e) {
        err('save failed', e);
        return 0;
      }
    };
    if (immediate) return write();
    saveSnapTimer = setTimeout(write, 300);
    return 0;
  }
  function restore() {
    try {
      var savedText = null;
      try { savedText = localStorage.getItem(LS_TEXT_KEY); } catch (e) {}
      var raw = localStorage.getItem(LS_KEY);
      if (!raw) {
        if (savedText) { taValue = savedText; currentList = parseAwbs(taValue); rebuildIndex(); }
        return;
      }
      var o = JSON.parse(raw);
      if (o && o.v === 2 && o.r) {
        taValue = savedText != null ? savedText : (o.text || '');
        var rMap = o.r, ks = Object.keys(rMap);
        for (var i = 0; i < ks.length; i++) {
          var k = ks[i], t = rMap[k];
          if (!Array.isArray(t)) continue;
          var st = t[12] || 'error', errTxt = t[13] || '';
          if (st === 'error' && /^HTTP 400$/.test(str(errTxt))) { st = 'notfound'; errTxt = '3PL shipment not found'; }
          if (st === 'multi') st = 'found';
          results[k] = {
            awb: t[0] || k, at: t[1] ? t[1] * 1000 : 0, n: t[2] || 0,
            refs: t[3] || [], cref: t[4] || [], via: t[5] || [],
            carrier: t[6] || '', service: t[7] || '', status: t[8] || '',
            scan: t[9] || '', loc: t[10] || '', ts: t[11] || 0,
            state: st, err: errTxt, phones: [], pnote: '', hasLivePhone: false
          };
        }
        currentList = parseAwbs(taValue);
        rebuildIndex();
      } else if (o && o.v === 1) {
        taValue = savedText != null ? savedText : (o.text || '');
        var oldRes = o.results || {};
        var oks = Object.keys(oldRes);
        for (var j = 0; j < oks.length; j++) {
          var ok = oks[j], e = oldRes[ok];
          if (!e) continue;
          if (e.state === 'error' && /^HTTP 400$/.test(str(e.err))) { e.state = 'notfound'; e.err = '3PL shipment not found'; }
          if (e.state === 'multi') e.state = 'found';
          e.phones = []; e.pnote = ''; e.hasLivePhone = false;
          results[ok] = e;
        }
        currentList = parseAwbs(taValue);
        rebuildIndex();
      }
    } catch (e) { err('restore failed', e); }
  }
  function readOpen() { try { return localStorage.getItem(OPEN_KEY) === '1'; } catch (e) { return false; } }

  /* ---------------- memoized rows & summary ---------------- */
  function getRowsAndSummary() {
    if (cachedRows && cachedRowsVer === dataVersion) return { rows: cachedRows, summary: cachedSummary };
    var n = currentList.length;
    var rows = new Array(n);
    var counts = { found: 0, multi: 0, noref: 0, notfound: 0, error: 0 };
    var dups = 0, nonEgy = 0, unclearPh = 0, failedRetryable = 0;
    var failedSeen = Object.create(null);

    for (var i = 0; i < n; i++) {
      var it = currentList[i], k = it.key;
      var dup = dupCounts[k] > 1;
      if (dup) dups++;
      var r = results[k];
      var repPend = !!pendingReport[k];
      var phPend = !!pendingPhone[k];
      var row;

      if (repPend) {
        row = {
          key: k, awb: it.awb, state: 'pending', dup: dup, phonePending: true,
          refs: [], via: [], cref: [], phones: [], pnote: '',
          hasForeign: false, hasUnclear: false,
          carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, n: 0, err: ''
        };
      } else if (!r) {
        row = {
          key: k, awb: it.awb, state: 'unchecked', dup: dup, phonePending: false,
          refs: [], via: [], cref: [], phones: [], pnote: '',
          hasForeign: false, hasUnclear: false,
          carrier: '', service: '', status: '', scan: '', loc: '', ts: 0, n: 0, err: ''
        };
      } else {
        var phs = r.phones || [];
        var hasForeign = false, hasUnclear = false;
        for (var p = 0; p < phs.length; p++) {
          var kind = phoneInfo(phs[p]).kind;
          if (kind === 'foreign') hasForeign = true;
          else if (kind === 'unclear') hasUnclear = true;
        }
        if (hasForeign) nonEgy++;
        if (hasUnclear) unclearPh++;
        var st = r.state || 'error';
        if (counts[st] != null) counts[st]++;
        var isFail = st === 'error' || (!!r.pnote && /^phone lookup failed/i.test(r.pnote));
        if (isFail && !failedSeen[k]) { failedSeen[k] = 1; failedRetryable++; }

        row = {
          key: k, awb: it.awb, state: st, dup: dup, phonePending: phPend,
          refs: r.refs || [], via: r.via || [], cref: (r.via && r.via.length) ? r.via : (r.cref || []),
          phones: phs, pnote: r.pnote || '', hasForeign: hasForeign, hasUnclear: hasUnclear,
          carrier: r.carrier || '', service: r.service || '', status: r.status || '',
          scan: r.scan || '', loc: r.loc || '', ts: r.ts || 0, n: r.n || 0, err: r.err || ''
        };
      }
      rows[i] = row;
    }

    cachedRows = rows;
    cachedSummary = { counts: counts, dups: dups, nonEgy: nonEgy, unclearPh: unclearPh, failedRetryable: failedRetryable };
    cachedRowsVer = dataVersion;
    return { rows: rows, summary: cachedSummary };
  }
  function rowVisible(r) {
    if (!activeFilter) return true;
    if (activeFilter === 'multi') return r.dup;
    if (activeFilter === 'nonegy') return r.hasForeign;
    if (activeFilter === 'phoneunclear') return r.hasUnclear;
    return r.state === activeFilter;
  }

  /* ---------------- UI + Virtualized Table ---------------- */
  function h(tag, props) {
    var el = document.createElement(tag);
    if (props) {
      var ks = Object.keys(props);
      for (var k = 0; k < ks.length; k++) {
        var key = ks[k], v = props[key];
        if (key === 'class') el.className = v;
        else if (key === 'style') el.style.cssText = v;
        else if (key.slice(0, 2) === 'on') el.addEventListener(key.slice(2), v);
        else if (v !== false && v != null) el.setAttribute(key, v);
      }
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
    '#ntsd-card .ntsd-wrap.ntsd-virt{max-height:560px;overflow-y:auto;border:1px solid #eef0f7;border-radius:6px}',
    '#ntsd-card .ntsd-wrap.ntsd-virt .ntsd-t thead th{position:sticky;top:0;background:#fff;z-index:2;box-shadow:0 1px 0 #e2e5f1}',
    '#ntsd-card table.ntsd-t{width:100%;border-collapse:collapse}',
    '#ntsd-card .ntsd-t th{text-align:left;font-size:11.5px;color:#7e859b;font-weight:600;padding:6px 8px;border-bottom:1px solid #e2e5f1;white-space:nowrap}',
    '#ntsd-card .ntsd-t td{padding:6px 8px;border-bottom:1px solid rgba(0,0,0,.06);vertical-align:top;color:#2b3440}',
    '#ntsd-card .ntsd-sp td{padding:0!important;border:0!important;background:transparent!important}',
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
  function filterName() {
    return activeFilter ? (activeFilter === 'nonegy' ? 'Not Egyptian phone' : activeFilter === 'phoneunclear' ? 'Phone unclear' : (LABEL[activeFilter] || activeFilter)) : '';
  }
  function setFilter(key) {
    activeFilter = (key === activeFilter) ? null : key;
    if (ui && ui.wrap) ui.wrap.scrollTop = 0;
    render();
  }
  function chip(label, key, n, style, title) {
    var on = key !== null && activeFilter === key;
    var ok = n || on || key === null;
    return h('span', {
      class: 'ntsd-cnt ntsd-click' + (n || key === null ? '' : ' z') + (on ? ' act' : ''),
      style: style,
      title: title || (key === null ? 'Show all' : 'Click to filter / click again to clear'),
      role: 'button', tabindex: '0', 'aria-pressed': on ? 'true' : 'false',
      onclick: function () { if (ok) setFilter(key); },
      onkeydown: function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); if (ok) setFilter(key); } }
    }, label + ' ' + n);
  }

  /* Virtual scroll state */
  var vShown = [];
  var vTops = new Int32Array(1);
  var vTotalH = 0;
  var vTotalRows = 0;
  var lastStart = -1, lastEnd = -1;
  var scrollRaf = 0;
  var perfRenderCount = 0, perfRenderMs = 0;

  function rowNoteText(r) {
    if (r.refs.length) return '';
    if (r.state === 'notfound') return r.err || 'not found';
    if (r.state === 'noref') return 'rows found but reference_nr is empty';
    if (r.state === 'error') return r.err;
    if (r.state === 'unchecked') return 'not checked';
    return '';
  }
  function estimateRowHeight(r) {
    if (r.state === 'pending') return 31;
    var crefLines = Math.max(1, r.cref.length);
    var refLines = r.refs.length ? r.refs.length : (rowNoteText(r) ? 2 : 1);
    var phoneLines = r.phonePending ? 1 : (r.phones.length ? r.phones.length * 2 : (r.pnote ? 2 : 1));
    var scanLines = r.loc ? 2 : 1;
    var maxLines = Math.max(crefLines, refLines, phoneLines, scanLines);
    return 14 + maxLines * 18;
  }
  function buildRowElement(r, nowMs) {
    var tr = document.createElement('tr');
    if (r.state !== 'found' && COLOR[r.state]) tr.style.background = COLOR[r.state];

    var tdAwb = document.createElement('td');
    tdAwb.className = 'ntsd-copy';
    tdAwb.title = 'Click to copy';
    tdAwb.setAttribute('data-copy', r.awb);
    tdAwb.setAttribute('data-msg', 'Copied ' + r.awb);
    tdAwb.textContent = r.awb;
    tr.appendChild(tdAwb);

    var crCell = document.createElement('td');
    if (r.state === 'pending') {
      crCell.textContent = '...';
    } else if (r.cref.length) {
      var crTitle = r.via.length ? 'Client Reference found in creq-leg for the CR number - click to copy' : 'Client reference returned by the report - click to copy';
      for (var ci = 0; ci < r.cref.length; ci++) {
        var cDiv = document.createElement('div');
        cDiv.className = 'ntsd-copy';
        cDiv.title = crTitle;
        cDiv.setAttribute('data-copy', r.cref[ci]);
        cDiv.setAttribute('data-msg', 'Copied ' + r.cref[ci]);
        cDiv.textContent = r.cref[ci];
        crCell.appendChild(cDiv);
      }
    } else {
      crCell.textContent = '-';
    }
    tr.appendChild(crCell);

    var refCell = document.createElement('td');
    if (r.state === 'pending') {
      refCell.textContent = '...';
    } else if (r.refs.length) {
      for (var ri = 0; ri < r.refs.length; ri++) {
        var rDiv = document.createElement('div');
        rDiv.className = 'ntsd-copy';
        rDiv.title = 'Click to copy';
        rDiv.setAttribute('data-copy', r.refs[ri]);
        rDiv.setAttribute('data-msg', 'Copied ' + r.refs[ri]);
        rDiv.appendChild(document.createTextNode(r.refs[ri]));
        if (ri === 0 && r.refs.length > 1) {
          var badge = document.createElement('span');
          badge.className = 'ntsd-multi';
          badge.title = 'This AWB has more than one reference_nr';
          badge.textContent = 'multiple';
          rDiv.appendChild(badge);
        }
        refCell.appendChild(rDiv);
      }
    } else {
      refCell.appendChild(document.createTextNode('-'));
      var note = rowNoteText(r);
      if (note) {
        var nDiv = document.createElement('div');
        nDiv.className = 'ntsd-sub';
        nDiv.textContent = note;
        refCell.appendChild(nDiv);
      }
    }
    tr.appendChild(refCell);

    var phCell = document.createElement('td');
    phCell.className = 'ntsd-ph';
    if (r.state === 'pending' || r.phonePending) {
      phCell.textContent = '...';
    } else if (r.phones.length) {
      for (var pi = 0; pi < r.phones.length; pi++) {
        var info = phoneInfo(r.phones[pi]);
        var pWrap = document.createElement('div');
        var pSpan = document.createElement('span');
        pSpan.className = 'ntsd-copy';
        pSpan.title = 'Click to copy (paste in the sheet as 01064257955)';
        pSpan.setAttribute('data-copy', "'" + info.local);
        pSpan.setAttribute('data-msg', 'Copied phone number - paste and the sheet shows 01064257955');
        pSpan.textContent = info.display;
        pWrap.appendChild(pSpan);
        var pTag = document.createElement('div');
        pTag.className = 'ntsd-pk ntsd-pk-' + info.kind;
        pTag.title = info.title;
        pTag.textContent = info.label;
        pWrap.appendChild(pTag);
        phCell.appendChild(pWrap);
      }
    } else {
      phCell.appendChild(document.createTextNode('-'));
      phCell.title = r.pnote || 'Phone numbers are not saved in the browser - press Track all to load them';
      if (r.pnote) {
        var pSub = document.createElement('div');
        pSub.className = 'ntsd-sub';
        pSub.textContent = r.pnote;
        phCell.appendChild(pSub);
      }
    }
    tr.appendChild(phCell);

    var tdCar = document.createElement('td');
    tdCar.className = 'ntsd-c-hide';
    tdCar.textContent = r.carrier || '-';
    tr.appendChild(tdCar);

    var tdSvc = document.createElement('td');
    tdSvc.className = 'ntsd-c-hide';
    tdSvc.textContent = r.service || '-';
    tr.appendChild(tdSvc);

    var tdSt = document.createElement('td');
    tdSt.textContent = r.status || '-';
    tr.appendChild(tdSt);

    var tdScan = document.createElement('td');
    tdScan.appendChild(document.createTextNode(r.scan || '-'));
    if (r.loc) {
      var lDiv = document.createElement('div');
      lDiv.className = 'ntsd-sub';
      lDiv.textContent = r.loc;
      tdScan.appendChild(lDiv);
    }
    tr.appendChild(tdScan);

    var tdEv = document.createElement('td');
    tdEv.className = 'ntsd-c-hide';
    if (r.ts) {
      var eDiv = document.createElement('div');
      eDiv.appendChild(document.createTextNode(fmtLocal(r.ts)));
      var ag = document.createElement('span');
      ag.className = 'ntsd-ago';
      ag.title = 'Time since the last scan';
      ag.textContent = ago(r.ts, nowMs) + ' ago';
      eDiv.appendChild(ag);
      tdEv.appendChild(eDiv);
    } else {
      tdEv.textContent = '-';
    }
    tr.appendChild(tdEv);

    var tdRe = document.createElement('td');
    var btn = document.createElement('button');
    btn.className = 'ntsd-re';
    btn.type = 'button';
    btn.title = 'Re-check';
    btn.disabled = running;
    btn.setAttribute('data-recheck', r.key);
    btn.textContent = '\u21bb';
    tdRe.appendChild(btn);
    tr.appendChild(tdRe);

    return tr;
  }

  function lowerBound(arr, target, len) {
    var lo = 0, hi = len;
    while (lo < hi) {
      var mid = (lo + hi) >>> 1;
      if (arr[mid] < target) lo = mid + 1;
      else hi = mid;
    }
    return lo;
  }
  function makeSpacer(px) {
    var tr = document.createElement('tr');
    tr.className = 'ntsd-sp';
    var td = document.createElement('td');
    td.colSpan = 10;
    td.style.height = px + 'px';
    tr.appendChild(td);
    return tr;
  }
  function renderVisibleRows(force) {
    if (!ui) return;
    var n = vShown.length;
    if (!n) {
      if (force || lastStart !== 0 || lastEnd !== 0) {
        ui.tbody.textContent = '';
        if (vTotalRows > 0) {
          ui.tbody.appendChild(h('tr', { class: 'ntsd-empty' }, h('td', { colspan: '10' }, 'No rows match this filter')));
        }
        lastStart = 0; lastEnd = 0;
      }
      return;
    }
    var nowMs = Date.now();
    if (n <= VIRT_THRESHOLD) {
      if (!force && lastStart === 0 && lastEnd === n) return;
      var frag = document.createDocumentFragment();
      for (var i = 0; i < n; i++) frag.appendChild(buildRowElement(vShown[i], nowMs));
      ui.tbody.textContent = '';
      ui.tbody.appendChild(frag);
      lastStart = 0; lastEnd = n;
      return;
    }
    var scrollTop = ui.wrap ? ui.wrap.scrollTop : 0;
    var viewH = (ui.wrap && ui.wrap.clientHeight) ? ui.wrap.clientHeight : 560;
    var topTarget = Math.max(0, scrollTop - VIRT_OVERSCAN_PX);
    var botTarget = scrollTop + viewH + VIRT_OVERSCAN_PX;
    var startIdx = Math.max(0, lowerBound(vTops, topTarget, n) - 1);
    var endIdx = Math.min(n, lowerBound(vTops, botTarget, n) + 1);
    if (!force && startIdx === lastStart && endIdx === lastEnd) return;

    var fragV = document.createDocumentFragment();
    var topPad = vTops[startIdx];
    var botPad = Math.max(0, vTotalH - vTops[endIdx]);
    if (topPad > 0) fragV.appendChild(makeSpacer(topPad));
    for (var j = startIdx; j < endIdx; j++) fragV.appendChild(buildRowElement(vShown[j], nowMs));
    if (botPad > 0) fragV.appendChild(makeSpacer(botPad));
    ui.tbody.textContent = '';
    ui.tbody.appendChild(fragV);
    lastStart = startIdx; lastEnd = endIdx;
  }

  var renderTimer = 0, renderRaf = 0;
  function scheduleRender() {
    if (renderTimer || renderRaf) return;
    var delay = currentList.length > 500 ? 220 : 80;
    renderTimer = setTimeout(function () {
      renderTimer = 0;
      renderRaf = requestAnimationFrame(function () {
        renderRaf = 0;
        render();
      });
    }, delay);
  }
  function render() {
    if (!ui) return;
    var rt0 = now();
    try {
      var data = getRowsAndSummary();
      var rows = data.rows, s = data.summary, counts = s.counts;
      var shown = activeFilter ? rows.filter(rowVisible) : rows;
      vShown = shown;
      vTotalRows = rows.length;

      ui.sum.textContent = rows.length
        ? (activeFilter ? shown.length + ' of ' + rows.length + ' AWBs \u00b7 ' + filterName() : rows.length + ' AWBs') + (running ? ' \u00b7 running...' : '')
        : '';

      ui.counts.textContent = '';
      ui.counts.appendChild(chip('Total', null, rows.length, 'background:#eef0f7', 'Show all'));
      for (var oi = 0; oi < ORDER.length; oi++) {
        var sk = ORDER[oi];
        if (sk === 'multi') ui.counts.appendChild(chip(LABEL.multi, 'multi', s.dups, 'background:' + COLOR.multi + ';color:#a4160c', 'AWB pasted more than once in the list - click to filter'));
        else ui.counts.appendChild(chip(LABEL[sk], sk, counts[sk], 'background:' + COLOR[sk]));
      }
      ui.counts.appendChild(chip('Not Egyptian phone', 'nonegy', s.nonEgy, 'background:#ffd0cb;color:#a4160c', 'Customer phone is not an Egyptian number - click to filter'));
      ui.counts.appendChild(chip('Phone unclear', 'phoneunclear', s.unclearPh, 'background:#fff4bf', 'Phone format could not be classified - click to filter'));

      var useVirt = shown.length > VIRT_THRESHOLD;
      ui.wrap.classList.toggle('ntsd-virt', useVirt);
      if (useVirt) {
        if (vTops.length < shown.length + 1) vTops = new Int32Array(shown.length + 1);
        var y = 0;
        for (var i = 0; i < shown.length; i++) {
          vTops[i] = y;
          y += estimateRowHeight(shown[i]);
        }
        vTops[shown.length] = y;
        vTotalH = y;
      }

      if (card && card.classList.contains('ntsd-open')) renderVisibleRows(true);

      ui.btnTrack.disabled = running;
      ui.btnForce.disabled = running;
      ui.btnClear.disabled = running;
      ui.btnRetry.disabled = running || !s.failedRetryable;
      ui.btnRetry.textContent = s.failedRetryable ? ('Retry failed (' + s.failedRetryable + ')') : 'Retry failed';

      perfRenderCount++;
      perfRenderMs += (now() - rt0);
    } catch (e) { err('render', e); }
  }

  function tableRows() {
    var rows = getRowsAndSummary().rows;
    var nowMs = Date.now();
    var out = [['AWB', 'Client Reference', 'Reference nr', 'Phone number', 'Phone check', 'Carrier', 'Service type', 'Status', 'Last scan', 'Location', 'Last scan time', 'Ago', 'Rows', 'Result']];
    for (var i = 0; i < rows.length; i++) {
      var r = rows[i];
      if (!rowVisible(r)) continue;
      var phLocals = new Array(r.phones.length), phLabels = new Array(r.phones.length);
      for (var p = 0; p < r.phones.length; p++) {
        var inf = phoneInfo(r.phones[p]);
        phLocals[p] = inf.local;
        phLabels[p] = inf.label;
      }
      var cols = [
        r.awb, r.cref.join(' | '), r.refs.join(' | '),
        phLocals.join(' | '), phLabels.join(' | '),
        r.carrier, r.service, r.status, r.scan, r.loc,
        r.ts ? fmtLocal(r.ts) : '', r.ts ? ago(r.ts, nowMs) : '',
        r.n || '', (LABEL[r.state] || r.state) + (r.dup ? ' (added twice)' : '')
      ];
      for (var c = 0; c < cols.length; c++) cols[c] = String(cols[c] == null ? '' : cols[c]).replace(/[\t\r\n]+/g, ' ');
      out.push(cols);
    }
    return out;
  }
  function toTSV() {
    var rows = tableRows();
    var lines = new Array(rows.length);
    for (var i = 0; i < rows.length; i++) {
      var cells = rows[i];
      if (i && cells[3]) { cells = cells.slice(); cells[3] = "'" + cells[3]; }
      lines[i] = cells.join('\t');
    }
    return lines.join('\n');
  }

  function applyOpen(o) {
    if (!card || !ui) return;
    card.classList.toggle('ntsd-open', o);
    ui.chev.textContent = o ? '\u25be' : '\u25b8';
    ui.head.setAttribute('aria-expanded', o ? 'true' : 'false');
    if (o) renderVisibleRows(true);
  }
  function toggleOpen() {
    var o = !(card && card.classList.contains('ntsd-open'));
    applyOpen(o);
    try { localStorage.setItem(OPEN_KEY, o ? '1' : '0'); } catch (e) {}
  }

  function build() {
    var ta = h('textarea', { placeholder: 'Paste AWBs (PH...) or CR numbers (CR02N02M...) here: one per line or separated by comma / space / ; / |', spellcheck: 'false' });
    ta.value = taValue;
    ta.addEventListener('input', function () { taValue = ta.value; persistText(); });
    var btnTrack = h('button', { class: 'ntsd-b ntsd-p', type: 'button', onclick: function () { trackAll(false); } }, 'Track all');
    var btnForce = h('button', { class: 'ntsd-b', type: 'button', title: 'Bypass short-term cache and re-fetch every pasted AWB/CR', onclick: function () { trackAll(true); } }, 'Force refresh');
    var btnRetry = h('button', { class: 'ntsd-b', type: 'button', title: 'Retry only failed rows or failed phone lookups without restarting the full list', onclick: retryFailed }, 'Retry failed');
    var btnCopy = h('button', { class: 'ntsd-b', type: 'button', title: 'Paste in Excel or Google Sheets with Ctrl+V: the phone stays 01064257955 as text (the sheet hides the leading apostrophe of the phone cells)', onclick: function () { copyText(toTSV()); setProg('Table copied - the phone is pasted as 01064257955' + (activeFilter ? ' - filtered: ' + filterName() : '')); } }, 'Copy table');
    var btnClear = h('button', { class: 'ntsd-b', type: 'button', onclick: clearAll }, 'Clear');
    var prog = h('div', { class: 'ntsd-prog' });
    var counts = h('div', { class: 'ntsd-counts' });
    var tbody = h('tbody');
    tbody.addEventListener('click', function (ev) {
      var t = ev.target;
      if (!t || !t.closest) return;
      var reBtn = t.closest('button.ntsd-re');
      if (reBtn) {
        if (running) return;
        var rk = reBtn.getAttribute('data-recheck');
        if (rk) runKeys([rk], { force: true });
        return;
      }
      var cp = t.closest('.ntsd-copy');
      if (cp) {
        var val = cp.getAttribute('data-copy');
        if (val != null) {
          copyText(val);
          setProg(cp.getAttribute('data-msg') || ('Copied ' + val));
        }
      }
    });
    var table = h('table', { class: 'ntsd-t' },
      h('thead', null, h('tr', null, h('th', null, 'AWB'), h('th', null, 'Client Reference'), h('th', null, 'Reference nr'), h('th', null, 'Phone number'), h('th', { class: 'ntsd-c-hide' }, 'Carrier'), h('th', { class: 'ntsd-c-hide' }, 'Service type'), h('th', null, 'Status'), h('th', null, 'Last scan'), h('th', { class: 'ntsd-c-hide' }, 'Last event'), h('th', null, ''))),
      tbody);
    var wrap = h('div', { class: 'ntsd-wrap' }, table);
    wrap.addEventListener('scroll', function () {
      if (vShown.length <= VIRT_THRESHOLD || scrollRaf) return;
      scrollRaf = requestAnimationFrame(function () {
        scrollRaf = 0;
        renderVisibleRows(false);
      });
    }, { passive: true });
    var chev = h('span', { class: 'ntsd-chev' }, '\u25b8');
    var sum = h('span', { class: 'ntsd-sum' });
    var head = h('div', {
      class: 'ntsd-head', role: 'button', tabindex: '0', title: 'Show / hide the tracker', onclick: toggleOpen,
      onkeydown: function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); toggleOpen(); } }
    }, chev, h('span', { class: 'ntsd-title' }, 'TPL bulk tracker (AWB \u2192 reference_nr)'), sum);
    var body = h('div', { class: 'ntsd-body' }, ta, h('div', { class: 'ntsd-btns' }, btnTrack, btnForce, btnRetry, btnCopy, btnClear), prog, counts, wrap);
    var el = h('div', { id: CARD_ID }, head, body);
    ui = { head: head, chev: chev, sum: sum, ta: ta, btnTrack: btnTrack, btnForce: btnForce, btnRetry: btnRetry, btnCopy: btnCopy, btnClear: btnClear, prog: prog, counts: counts, tbody: tbody, wrap: wrap };
    return el;
  }

  /* ---------------- adaptive AIMD + latency-aware pool helper ---------------- */
  function createAdaptivePool(opts) {
    var q = [], qHead = 0;
    var inflight = 0, retrying = 0, sealed = false;
    var limit = opts.start, minL = opts.min, ceiling = opts.max;
    var okStreak = 0, wave = 0, backoffUntil = 0, spacingMs = 0, nextLaunchAt = 0;
    var emaMs = 0, baseMs = 0, okSamples = 0, totalMs = 0;
    var pumpTimer = 0, resolveDone;
    var done = new Promise(function (r) { resolveDone = r; });

    function checkFinish() {
      if ((sealed || opts.isStopped()) && (opts.isStopped() || qHead >= q.length) && inflight === 0 && retrying === 0) {
        resolveDone({ avgMs: okSamples ? Math.round(totalMs / okSamples) : 0, finalLimit: limit });
        return true;
      }
      return false;
    }
    function schedulePump(waitMs) {
      if (pumpTimer) return;
      pumpTimer = setTimeout(function () { pumpTimer = 0; pump(); }, Math.max(10, waitMs));
    }
    function pump() {
      if (checkFinish()) return;
      if (opts.isStopped() || qHead >= q.length) return;
      var t = now();
      var wait = Math.max(backoffUntil - t, nextLaunchAt - t);
      if (wait > 0) { schedulePump(wait + 5); return; }
      while (!opts.isStopped() && inflight < limit && qHead < q.length) {
        var task = q[qHead++];
        if (qHead > 256 && qHead * 2 >= q.length) { q = q.slice(qHead); qHead = 0; }
        runTask(task);
        if (spacingMs > 0 && qHead < q.length) {
          nextLaunchAt = now() + spacingMs;
          schedulePump(spacingMs + 5);
          break;
        }
      }
    }
    async function runTask(task) {
      inflight++;
      var res;
      try { res = await opts.worker(task); } catch (e) { err(e); res = { ok: false }; }
      inflight--;

      if (res && res.rate) {
        if (opts.onRate) opts.onRate(task, res);
        if (res.requeue) q.push(task);
        if (now() >= backoffUntil) {
          wave++;
          okStreak = 0;
          var prev = limit;
          limit = Math.max(minL, Math.floor(limit / 2));
          ceiling = Math.max(minL, Math.min(ceiling, Math.max(minL + 1, prev - 1)));
          if (prev <= minL + 1) spacingMs = Math.min(spacingMs ? spacingMs * 2 : 120, 1000);
          var baseWait = Math.min(900 * Math.pow(1.75, Math.min(wave - 1, 5)), 8000);
          var jitter = 0.85 + Math.random() * 0.3;
          backoffUntil = now() + Math.max(res.retryAfterMs || 0, Math.round(baseWait * jitter));
        }
        pump();
        return;
      }

      if (res && res.retryLater) {
        retrying++;
        await sleep(res.delayMs || 250);
        retrying--;
        if (!opts.isStopped()) q.push(task);
        pump();
        return;
      }

      if (res && res.ok) {
        okSamples++;
        totalMs += res.ms || 0;
        emaMs = emaMs ? (emaMs * 0.85 + (res.ms || 0) * 0.15) : (res.ms || 0);
        if (okSamples >= 6 && (!baseMs || emaMs < baseMs)) baseMs = emaMs;
        if (now() >= backoffUntil && wave > 0) wave = Math.max(0, wave - 1);
        okStreak++;
        var healthy = !baseMs || emaMs < Math.max(baseMs * 1.85, 420);
        if (spacingMs > 0 && okStreak >= 8) {
          spacingMs = spacingMs <= 120 ? 0 : Math.floor(spacingMs / 2);
          okStreak = 0;
        } else if (okStreak >= (opts.upStep || 5) && limit < ceiling && healthy) {
          limit++;
          okStreak = 0;
        }
      }
      pump();
    }

    return {
      push: function (task) { q.push(task); pump(); },
      seal: function () { sealed = true; checkFinish(); },
      getLimit: function () { return limit; },
      done: done
    };
  }

  /* ---------------- coordinated two-stage runner ---------------- */
  async function runKeys(keys, opts) {
    if (running) return;
    opts = opts || {};
    var force = !!opts.force;
    var phoneOnlyMap = opts.phoneOnlyMap || Object.create(null);

    running = true;
    perfRenderCount = 0; perfRenderMs = 0;
    var t0 = now(), nowMs = Date.now();

    // Deduplicate input keys while preserving paste order
    var uniqAll = [], seen = Object.create(null);
    for (var i = 0; i < keys.length; i++) {
      var k0 = keys[i];
      if (!seen[k0]) { seen[k0] = 1; uniqAll.push(k0); }
    }

    // Short-TTL in-memory cache check (never skips restored phone-less rows or errored rows)
    var workKeys = uniqAll;
    var skippedFresh = 0;
    if (!force && uniqAll.length > 1) {
      var stale = [];
      for (var fi = 0; fi < uniqAll.length; fi++) {
        var fk = uniqAll[fi], er = results[fk];
        var isFresh = !phoneOnlyMap[fk] && er && er.hasLivePhone && er.state !== 'error' &&
          !(er.pnote && /^phone lookup failed/i.test(er.pnote)) &&
          er.at && (nowMs - er.at < FRESH_TTL_MS);
        if (isFresh) skippedFresh++;
        else stale.push(fk);
      }
      if (stale.length > 0) {
        workKeys = stale;
      } else {
        // User clicked Track all again when every row was fresh -> refresh all rather than no-oping
        skippedFresh = 0;
        workKeys = uniqAll;
      }
    }

    var awbKeys = [], crKeys = [], phoneOnlyKeys = [];
    pendingReport = Object.create(null);
    pendingPhone = Object.create(null);

    for (var wi = 0; wi < workKeys.length; wi++) {
      var wk = workKeys[wi], awb = displayOf(wk);
      if (phoneOnlyMap[wk] && results[wk] && results[wk].state !== 'error') {
        phoneOnlyKeys.push(wk);
        pendingPhone[wk] = 1;
      } else if (CR_RE.test(awb)) {
        crKeys.push(wk);
        pendingReport[wk] = 1;
        pendingPhone[wk] = 1;
      } else {
        awbKeys.push(wk);
        pendingReport[wk] = 1;
        pendingPhone[wk] = 1;
      }
    }
    bumpData();
    render();

    var stats = {
      totalRows: keys.length,
      uniqWork: workKeys.length,
      skippedFresh: skippedFresh,
      reportBatchReqs: 0,
      reportBatchSplits: 0,
      reportSingleReqs: 0,
      reportProbeReqs: 0,
      reportCoalesced: 0,
      reportRateEvents: 0,
      legReqs: 0,
      legCoalesced: 0,
      legRateEvents: 0,
      errs: 0,
      doneUniq: 0
    };
    var runState = { auth: false, reportActive: awbKeys.length > 0 || crKeys.length > 0 };
    var batchAttempts = 0, batch400s = 0, batchCleanStreak = 0;
    var savedCheckpoint = 0;

    // Coalescing & memo maps for this run
    var legMemo = Object.create(null);         // memoKey -> { phones, pnote }
    var legWaiters = Object.create(null);      // memoKey -> [awbKey, ...]
    var reportSingleCache = Object.create(null); // refKey -> { json, note, error, ... }
    var reportSingleWaiters = Object.create(null); // refKey -> [cb, ...]

    var reportPool = null, legPool = null;

    function updateProgress(lastLabel) {
      var rLim = reportPool ? reportPool.getLimit() : 0;
      var lLim = legPool ? legPool.getLimit() : 0;
      setProg(
        'Looking up ' + stats.doneUniq + '/' + stats.uniqWork +
        ' (R:x' + rLim + ' \u00b7 L:x' + lLim + '): ' + lastLabel
      );
      if (stats.doneUniq - savedCheckpoint >= 250) {
        savedCheckpoint = stats.doneUniq;
        persistResults(false);
      }
    }
    function markKeyComplete(k, label) {
      stats.doneUniq++;
      bumpData();
      updateProgress(label || displayOf(k));
      scheduleRender();
    }

    function applyPhoneToKey(k, phones, pnote) {
      var res = results[k];
      if (res) {
        res.phones = phones ? phones.slice() : [];
        res.pnote = pnote || '';
        res.hasLivePhone = !(/^phone lookup failed/i.test(res.pnote));
      }
      delete pendingPhone[k];
      markKeyComplete(k, displayOf(k));
    }

    function enqueuePhoneLookup(k, ident) {
      var memoKey = 'ref:' + String(ident).toLowerCase();
      var cached = legMemo[memoKey];
      if (cached) {
        stats.legCoalesced++;
        applyPhoneToKey(k, cached.phones, cached.pnote);
        return;
      }
      var waiters = legWaiters[memoKey];
      if (waiters) {
        stats.legCoalesced++;
        waiters.push(k);
        return;
      }
      legWaiters[memoKey] = [k];
      legPool.push({ kind: 'phone', memoKey: memoKey, ident: ident, rateTries: 0, errTries: 0 });
    }

    function applyReportResultToAwb(k, r) {
      var awb = displayOf(k);
      delete pendingReport[k];
      if (r && r.json) {
        try {
          var s = summarize(r.json, awb);
          if (r.note) s.err = r.note;
          s.phones = [];
          s.pnote = '';
          s.hasLivePhone = false;
          results[k] = s;
          var ident = (s.cref && s.cref.length) ? s.cref[0] : awb;
          bumpData();
          scheduleRender();
          enqueuePhoneLookup(k, ident);
          return;
        } catch (e) {
          err(e);
          r = { error: 'unexpected response' };
        }
      }
      stats.errs++;
      results[k] = { awb: awb, state: 'error', err: (r && r.error) || 'failed', refs: [], cref: [], via: [], phones: [], pnote: '', hasLivePhone: false, at: Date.now() };
      delete pendingPhone[k];
      markKeyComplete(k, awb);
    }

    // Helper for CR client_ref lookups through Report Pool with coalescing
    function requestSingleReport(refStr, onDone) {
      var rk = refStr.toLowerCase();
      if (reportSingleCache[rk]) {
        stats.reportCoalesced++;
        onDone(reportSingleCache[rk]);
        return;
      }
      if (reportSingleWaiters[rk]) {
        stats.reportCoalesced++;
        reportSingleWaiters[rk].push(onDone);
        return;
      }
      reportSingleWaiters[rk] = [onDone];
      reportPool.push({ kind: 'single', ref: refStr, rk: rk, rateTries: 0, errTries: 0 });
    }

    function dispatchCrReport(crKey, refs, phones) {
      var awb = displayOf(crKey);
      var use = refs.slice(0, 3);
      var got = new Array(use.length);
      var rem = use.length;

      function settleOne(idx, r) {
        got[idx] = r;
        if (--rem > 0) return;
        delete pendingReport[crKey];
        delete pendingPhone[crKey];
        if (runState.auth) return;

        var rows = [];
        for (var j = 0; j < got.length; j++) {
          var g = got[j];
          if (!g || !g.json) {
            stats.errs++;
            results[crKey] = {
              awb: awb, state: 'error', err: (g && g.error) || 'failed',
              refs: [], cref: [], via: refs, phones: phones, pnote: '', hasLivePhone: true, at: Date.now()
            };
            markKeyComplete(crKey, awb);
            return;
          }
          var gRows = rowsOf(g.json);
          for (var m = 0; m < gRows.length; m++) rows.push(gRows[m]);
        }
        try {
          var s = summarize({ rows: rows }, awb);
          s.via = refs;
          s.phones = phones;
          s.pnote = '';
          s.hasLivePhone = true;
          results[crKey] = s;
        } catch (e) {
          err(e);
          stats.errs++;
          results[crKey] = { awb: awb, state: 'error', err: 'unexpected response', refs: [], cref: [], via: refs, phones: phones, pnote: '', hasLivePhone: true, at: Date.now() };
        }
        markKeyComplete(crKey, awb);
      }

      for (var u = 0; u < use.length; u++) {
        (function (idx, refStr) {
          requestSingleReport(refStr, function (res) { settleOne(idx, res); });
        })(u, use[u]);
      }
    }

    // 1. Probe batch capability once on non-CR AWBs (preserves all fetched results)
    var prefetched = Object.create(null);
    if (!batch.checked && awbKeys.length >= 2) {
      setProg('Probing batch support...');
      try { await probeBatch(awbKeys, prefetched, stats, runState); } catch (e) { err('probe', e); }
    }

    // 2. Create decoupled pools
    var useBatchMode = !!batch.field;
    var pendingCrCount = crKeys.length;

    legPool = createAdaptivePool({
      start: LEG_START, min: LEG_MIN, max: LEG_MAX, upStep: 5,
      isStopped: function () { return runState.auth; },
      onRate: function () { stats.legRateEvents++; },
      worker: async function (task) {
        var prio = runState.reportActive ? 'auto' : 'high';
        if (task.kind === 'phone') {
          stats.legReqs++;
          var sr = await creqSearch({ client_ref: task.ident }, prio);
          if (sr.auth) { runState.auth = true; return { ok: false }; }
          if (sr.rate) {
            task.rateTries++;
            if (task.rateTries <= 12) return { rate: true, requeue: true, retryAfterMs: sr.retryAfterMs };
            sr = { error: 'rate limited (429)' };
          }
          if (!sr.list && sr.transient && task.errTries < 2) {
            task.errTries++;
            return { retryLater: true, delayMs: 250 * task.errTries };
          }
          var phones = [], pnote = '';
          if (sr.list) {
            phones = phonesFrom(sr.list);
            if (!phones.length) pnote = sr.list.length ? 'no customer phone in creq-leg' : 'no result in creq-leg';
            legMemo[task.memoKey] = { phones: phones, pnote: pnote };
          } else {
            pnote = 'phone lookup failed: ' + (sr.error || '');
          }
          var ws = legWaiters[task.memoKey] || [];
          delete legWaiters[task.memoKey];
          for (var i = 0; i < ws.length; i++) applyPhoneToKey(ws[i], phones, pnote);
          return { ok: !!sr.list, ms: sr.ms || 0 };
        }

        // CR resolution task
        var crKey = task.key, awb = displayOf(crKey);
        stats.legReqs++;
        var srCr = await creqSearch({ creq_nr: awb }, 'high');
        if (srCr.auth) { runState.auth = true; pendingCrCount--; maybeSealReport(); return { ok: false }; }
        if (srCr.rate) {
          task.rateTries++;
          if (task.rateTries <= 12) return { rate: true, requeue: true, retryAfterMs: srCr.retryAfterMs };
          srCr = { error: 'creq-leg rate limited (429)' };
        }
        if (!srCr.list && srCr.transient && task.errTries < 2) {
          task.errTries++;
          return { retryLater: true, delayMs: 250 * task.errTries };
        }
        if (!srCr.list) {
          stats.errs++;
          delete pendingReport[crKey];
          delete pendingPhone[crKey];
          results[crKey] = { awb: awb, state: 'error', err: srCr.error || 'creq-leg failed', refs: [], cref: [], via: [], phones: [], pnote: '', hasLivePhone: false, at: Date.now() };
          markKeyComplete(crKey, awb);
          pendingCrCount--; maybeSealReport();
          return { ok: false };
        }
        var refs = clientRefsFrom(srCr.list), phs = phonesFrom(srCr.list);
        if (!srCr.list.length || !refs.length) {
          delete pendingReport[crKey];
          delete pendingPhone[crKey];
          results[crKey] = {
            awb: awb, state: 'notfound',
            err: !srCr.list.length ? 'no result in creq-leg for this CR' : 'creq-leg returned no client reference for this CR',
            refs: [], cref: [], via: [], phones: phs, pnote: '', hasLivePhone: true, at: Date.now()
          };
          markKeyComplete(crKey, awb);
          pendingCrCount--; maybeSealReport();
          return { ok: true, ms: srCr.ms || 0 };
        }
        dispatchCrReport(crKey, refs, phs);
        pendingCrCount--; maybeSealReport();
        return { ok: true, ms: srCr.ms || 0 };
      }
    });

    reportPool = createAdaptivePool({
      start: useBatchMode ? REPORT_BATCH_START : REPORT_SINGLE_START,
      min: useBatchMode ? REPORT_BATCH_MIN : REPORT_SINGLE_MIN,
      max: useBatchMode ? REPORT_BATCH_MAX : REPORT_SINGLE_MAX,
      upStep: useBatchMode ? 4 : 5,
      isStopped: function () { return runState.auth; },
      onRate: function () { stats.reportRateEvents++; },
      worker: async function (task) {
        if (task.kind === 'batch') {
          var bKeys = task.keys;
          var refs = new Array(bKeys.length);
          for (var i = 0; i < bKeys.length; i++) refs[i] = displayOf(bKeys[i]);
          stats.reportBatchReqs++;
          batchAttempts++;
          var res = await fetchMany(refs, batch.style);
          if (res.auth) { runState.auth = true; return { ok: false }; }
          if (res.rate) {
            task.rateTries++;
            if (task.rateTries <= 12) return { rate: true, requeue: true, retryAfterMs: res.retryAfterMs };
            // Fall back to singles after repeated rate limits on this chunk
            for (var ri = 0; ri < bKeys.length; ri++) enqueueAwbSingle(bKeys[ri]);
            return { ok: false };
          }
          if (res.transient && task.errTries < 1) {
            task.errTries++;
            return { retryLater: true, delayMs: 300 };
          }
          if (res.json) {
            var map = groupRows(res.json, batch.field);
            if (map) {
              batchCleanStreak++;
              if (batchCleanStreak >= 3 && batch.size < BATCH_MAX_SIZE) batch.size = BATCH_MAX_SIZE;
              for (var mi = 0; mi < bKeys.length; mi++) {
                var mk = bKeys[mi], mRows = map[mk];
                if (mRows) {
                  var rObj = { json: { rows: mRows } };
                  reportSingleCache[mk] = rObj;
                  applyReportResultToAwb(mk, rObj);
                } else {
                  // Not in batch response: ask individually (never assume not found)
                  enqueueAwbSingle(mk);
                }
              }
              return { ok: true, ms: res.ms || 0 };
            }
          }
          // Batch refused (e.g. HTTP 400 from a missing shipment) or unattributable
          batchCleanStreak = 0;
          batch.size = BATCH_BASE_SIZE;
          if (res.status === 400) batch400s++;
          var rate400 = batchAttempts >= 4 ? (batch400s / batchAttempts) : 0;
          if (res.status === 400 && bKeys.length >= 8 && rate400 <= 0.35 && (task.depth || 0) < 2) {
            stats.reportBatchSplits++;
            var mid = bKeys.length >>> 1;
            reportPool.push({ kind: 'batch', keys: bKeys.slice(0, mid), depth: (task.depth || 0) + 1, rateTries: 0, errTries: 0 });
            reportPool.push({ kind: 'batch', keys: bKeys.slice(mid), depth: (task.depth || 0) + 1, rateTries: 0, errTries: 0 });
          } else {
            for (var fi = 0; fi < bKeys.length; fi++) enqueueAwbSingle(bKeys[fi]);
          }
          return { ok: false };
        }

        // Single report fetch (used for single-mode AWBs, batch fallbacks, and CR client_refs)
        stats.reportSingleReqs++;
        var r1 = await fetchOne(task.ref);
        if (r1.auth) { runState.auth = true; return { ok: false }; }
        if (r1.rate) {
          task.rateTries++;
          if (task.rateTries <= 12) return { rate: true, requeue: true, retryAfterMs: r1.retryAfterMs };
          r1 = { error: 'rate limited (429)' };
        }
        if (!r1.json && r1.transient && task.errTries < 2) {
          task.errTries++;
          return { retryLater: true, delayMs: 250 * task.errTries };
        }
        if (r1.json) reportSingleCache[task.rk] = r1;
        var ws = reportSingleWaiters[task.rk] || [];
        delete reportSingleWaiters[task.rk];
        for (var wi2 = 0; wi2 < ws.length; wi2++) ws[wi2](r1);
        return { ok: !!r1.json, ms: r1.ms || 0 };
      }
    });

    function enqueueAwbSingle(k) {
      requestSingleReport(displayOf(k), function (res) {
        if (!runState.auth) applyReportResultToAwb(k, res);
      });
    }

    var awbsDispatched = false;
    function maybeSealReport() {
      if (awbsDispatched && pendingCrCount <= 0) reportPool.seal();
    }

    // 3. Seed queues if not stopped by auth during probe
    if (!runState.auth) {
      // Phone-only retries (from Retry failed)
      for (var pi = 0; pi < phoneOnlyKeys.length; pi++) {
        var pk = phoneOnlyKeys[pi], pr = results[pk];
        var ident = (pr && pr.cref && pr.cref.length) ? pr.cref[0] : displayOf(pk);
        enqueuePhoneLookup(pk, ident);
      }

      // CR keys enter creq-leg pool immediately
      for (var ci = 0; ci < crKeys.length; ci++) {
        legPool.push({ kind: 'cr', key: crKeys[ci], rateTries: 0, errTries: 0 });
      }

      // Non-CR AWBs: drain prefetched first, then batch or single
      var remainingAwbs = [];
      for (var ai = 0; ai < awbKeys.length; ai++) {
        var ak = awbKeys[ai];
        if (prefetched[ak]) {
          if (prefetched[ak].json) reportSingleCache[ak] = prefetched[ak];
          applyReportResultToAwb(ak, prefetched[ak]);
          delete prefetched[ak];
        } else {
          remainingAwbs.push(ak);
        }
      }

      if (useBatchMode && remainingAwbs.length) {
        var idx = 0;
        while (idx < remainingAwbs.length) {
          var take = Math.min(batch.size, remainingAwbs.length - idx);
          // Guard GET query URL length
          while (take > 1) {
            var testRefs = new Array(take);
            for (var tr = 0; tr < take; tr++) testRefs[tr] = displayOf(remainingAwbs[idx + tr]);
            if (reportUrl(testRefs, batch.style).length <= BATCH_MAX_URL_LEN) break;
            take = Math.max(1, take - 5);
          }
          if (take === 1) enqueueAwbSingle(remainingAwbs[idx]);
          else reportPool.push({ kind: 'batch', keys: remainingAwbs.slice(idx, idx + take), depth: 0, rateTries: 0, errTries: 0 });
          idx += take;
        }
      } else {
        for (var si = 0; si < remainingAwbs.length; si++) enqueueAwbSingle(remainingAwbs[si]);
      }
      awbsDispatched = true;
      maybeSealReport();
    } else {
      reportPool.seal();
    }

    var repDone = await reportPool.done;
    runState.reportActive = false;
    legPool.seal();
    var legDone = await legPool.done;

    // Clean up any unfinished keys (e.g., session expired)
    for (var uk = 0; uk < workKeys.length; uk++) {
      var rk2 = workKeys[uk];
      if (pendingReport[rk2] || pendingPhone[rk2]) {
        if (pendingReport[rk2] || !results[rk2]) {
          results[rk2] = {
            awb: displayOf(rk2), state: 'error',
            err: runState.auth ? 'session expired - refresh the page / log in again' : 'incomplete - click Retry failed',
            refs: [], cref: [], via: [], phones: [], pnote: '', hasLivePhone: false, at: Date.now()
          };
        } else if (pendingPhone[rk2]) {
          results[rk2].pnote = runState.auth ? 'session expired - refresh the page / log in again' : 'phone lookup incomplete';
        }
        delete pendingReport[rk2];
        delete pendingPhone[rk2];
      }
    }

    running = false;
    bumpData();
    render();
    var savedBytes = persistResults(true);

    var wallSec = (now() - t0) / 1000;
    var notes = [];
    if (useBatchMode && stats.reportBatchReqs) notes.push(stats.reportBatchReqs + ' batch' + (stats.reportSingleReqs ? ' + ' + stats.reportSingleReqs + ' single' : '') + ' report');
    else if (stats.reportSingleReqs) notes.push(stats.reportSingleReqs + ' report');
    if (stats.legReqs) notes.push(stats.legReqs + ' creq-leg');
    var savedCalls = stats.legCoalesced + stats.reportCoalesced + stats.skippedFresh;
    if (savedCalls) notes.push(savedCalls + ' saved');
    if (stats.errs) notes.push(stats.errs + ' errors');
    var totalRates = stats.reportRateEvents + stats.legRateEvents;
    if (totalRates) notes.push(totalRates + ' rate retries');
    if (runState.auth) notes.push('session expired');

    setProg(
      'Done: ' + keys.length + ' AWBs in ' + wallSec.toFixed(1) + 's (' +
      Math.round(keys.length / Math.max(wallSec, 0.05)) + ' AWBs/s)' +
      (notes.length ? ' (' + notes.join('; ') + ')' : '')
    );

    log('benchmark', {
      rows: keys.length,
      uniqueProcessed: stats.uniqWork,
      skippedFresh: stats.skippedFresh,
      wallSec: +wallSec.toFixed(2),
      awbsPerSec: +(keys.length / Math.max(wallSec, 0.05)).toFixed(1),
      batchMode: useBatchMode ? (batch.style + ':' + batch.field) : 'single',
      reportBatchReqs: stats.reportBatchReqs,
      reportBatchSplits: stats.reportBatchSplits,
      reportSingleReqs: stats.reportSingleReqs,
      reportProbeReqs: stats.reportProbeReqs,
      reportCoalesced: stats.reportCoalesced,
      reportAvgRttMs: repDone.avgMs,
      reportFinalConcurrency: repDone.finalLimit,
      reportRateEvents: stats.reportRateEvents,
      legReqs: stats.legReqs,
      legCoalesced: stats.legCoalesced,
      legAvgRttMs: legDone.avgMs,
      legFinalConcurrency: legDone.finalLimit,
      legRateEvents: stats.legRateEvents,
      errors: stats.errs,
      renders: perfRenderCount,
      avgRenderMs: perfRenderCount ? +(perfRenderMs / perfRenderCount).toFixed(2) : 0,
      storageKB: +(savedBytes / 1024).toFixed(1)
    });
  }

  function trackAll(force) {
    try {
      if (running) return;
      taValue = ui.ta.value;
      var list = parseAwbs(taValue);
      if (!list.length) { setProg('Paste at least one AWB first'); return; }
      var skipped = 0;
      if (list.length > MAX_AWBS) { skipped = list.length - MAX_AWBS; list = list.slice(0, MAX_AWBS); }
      currentList = list;
      activeFilter = null;
      if (ui && ui.wrap) ui.wrap.scrollTop = 0;
      rebuildIndex();
      persistText();
      if (skipped) setProg('Only the first ' + MAX_AWBS + ' AWBs are checked (' + skipped + ' skipped)');
      var keys = new Array(list.length);
      for (var i = 0; i < list.length; i++) keys[i] = list[i].key;
      runKeys(keys, { force: !!force });
    } catch (e) { err(e); }
  }
  function retryFailed() {
    try {
      if (running) return;
      var keys = [], seen = Object.create(null), phoneOnlyMap = Object.create(null);
      for (var i = 0; i < currentList.length; i++) {
        var k = currentList[i].key;
        if (seen[k]) continue;
        var r = results[k];
        if (!r || r.state === 'error') {
          seen[k] = 1;
          keys.push(k);
        } else if (r.pnote && /^phone lookup failed/i.test(r.pnote)) {
          seen[k] = 1;
          phoneOnlyMap[k] = 1;
          keys.push(k);
        }
      }
      if (!keys.length) { setProg('No failed rows to retry'); return; }
      runKeys(keys, { force: true, phoneOnlyMap: phoneOnlyMap });
    } catch (e) { err(e); }
  }
  function clearAll() {
    if (running) return;
    results = Object.create(null);
    currentList = [];
    byKey = Object.create(null);
    dupCounts = Object.create(null);
    phoneCache = Object.create(null);
    phoneCacheSize = 0;
    taValue = '';
    activeFilter = null;
    bumpData();
    if (ui) ui.ta.value = '';
    try { localStorage.removeItem(LS_KEY); localStorage.removeItem(LS_TEXT_KEY); } catch (e) {}
    setProg('Cleared');
    render();
  }

  /* ---------------- mounting (the Control app is a single-page app) ---------------- */
  function titleEl() {
    var hs = document.querySelectorAll('h1,h2,h3,h4,h5,h6');
    for (var i = 0; i < hs.length; i++) {
      if (hs[i].textContent.trim().toLowerCase() === PAGE_CODE) return hs[i];
    }
    return null;
  }
  function inputEl() {
    var ins = document.querySelectorAll('input');
    for (var i = 0; i < ins.length; i++) {
      if (/3PL reference number/i.test(ins[i].getAttribute('placeholder') || '')) return ins[i];
    }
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
    if (!document.getElementById(STYLE_ID)) {
      var st = h('style', { id: STYLE_ID }); st.textContent = CSS; document.head.appendChild(st);
    }
    card = build();
    if (titleNode && titleNode.parentElement && titleNode.parentElement.parentElement) {
      var row = titleNode.parentElement;
      row.parentElement.insertBefore(card, row.nextSibling);
    } else if (inputNode) {
      var anchor = inputNode.closest('.MuiPaper-root') || inputNode.closest('form') || inputNode.parentElement;
      if (!anchor || !anchor.parentElement) { card = null; ui = null; return; }
      anchor.parentElement.insertBefore(card, anchor);
    } else {
      card = null; ui = null; return;
    }
    applyOpen(readOpen());
    render();
  }
  function ensure() {
    try {
      var t = titleEl(), inp = inputEl();
      var onPage = !!t || !!inp || urlMatch();
      if (!onPage) { if (card) removeCard(); return; }
      if (!t && !inp) return;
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
    log('ready v2.0.0');
  } catch (e) { err('init failed', e); }
})();
