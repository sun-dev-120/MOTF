/* ═══════════════════════════════════════════════════════════════════
   MOTF CHOREOGRAPHY MUSEUM · 2021–2026 — app.js
   3D 온라인 박물관 · three.js r128 (vendor/three.min.js)
   ═══════════════════════════════════════════════════════════════════ */
(function () {
  'use strict';

  /* ───────────────────────── 0. DATA ───────────────────────── */
  var YEARS = [2026, 2025, 2024, 2023, 2022, 2021];
  var RAW = Array.isArray(window.MOTF_WORKS) ? window.MOTF_WORKS : [];
  var WORKS = RAW.map(function (w, i) {
    var y = Number(w.year);
    var no = Number(w.no);
    var id = w.youtubeId && /^[\w-]{11}$/.test(w.youtubeId) ? w.youtubeId : null;
    return {
      uid: w.id || (y + '-' + no),
      year: y,
      no: no,
      artist: String(w.artist || ''),
      title: String(w.title || ''),
      displayName: String(w.artist || '') + ' : ' + String(w.title || ''),
      youtubeId: id,
      youtubeUrl: id ? 'https://www.youtube.com/watch?v=' + id : null,
      searchUrl: w.searchUrl || ('https://www.youtube.com/results?search_query=' + encodeURIComponent((w.artist || '') + ' ' + (w.title || ''))),
      videoTitle: w.videoTitle || '',
      channel: w.channel || '',
      _idx: 0, _view: null, _roomKey: null, _mat: null, _placeholder: null
    };
  }).sort(function (a, b) { return b.year - a.year || a.no - b.no; });

  var BY_YEAR = {};
  YEARS.forEach(function (y) { BY_YEAR[y] = []; });
  WORKS.forEach(function (w) { if (BY_YEAR[w.year]) { w._idx = BY_YEAR[w.year].length; BY_YEAR[w.year].push(w); } });
  var ALL_COUNT = WORKS.length;

  /* ───────────────────────── 1. CONSTANTS ───────────────────────── */
  var EYE = 1.62;
  var WALL_H = 6.2;
  var HALF_W = 3.7;               // gallery half width
  var FRAME_W = 3.0, FRAME_H = FRAME_W * 9 / 16;
  var FRAME_Y = 3.06;
  var PLAQUE_W = 2.56, PLAQUE_H = 0.70;
  var PLAQUE_Y = 1.56;
  var PITCH = 3.95;               // distance between frames along the wall
  var FIRST_Z = 3.5;              // first frame distance from entrance wall
  var Z0 = 10;                    // gallery entrance wall z (local)
  var LOBBY = { hx: 11, hz: 9.5, h: 7.4 };
  var RADIUS = 0.32;
  var FONT = '"Pretendard","Apple SD Gothic Neo","Malgun Gothic","Noto Sans KR","Noto Sans CJK KR",-apple-system,sans-serif';

  /* ───────────────────────── 2. DOM ───────────────────────── */
  function $(id) { return document.getElementById(id); }
  var canvas = $('scene');
  var elFade = $('fade'), elLoader = $('loader'), elHint = $('hint'), elTooltip = $('tooltip');
  var elRoomTag = $('roomTag'), elSelect = $('roomSelect');
  var elList = $('listView'), elListGrid = $('listGrid'), elListChips = $('listChips'), elListCount = $('listCount'), elListSearch = $('listSearch');
  var elHelp = $('helpPanel'), elModal = $('modal');
  var elJoystick = $('joystick'), elKnob = $('joyKnob');
  var elFallback = $('webglFallback');

  /* ───────────────────────── 3. STATE ───────────────────────── */
  var renderer, scene, camera;
  var rooms = {};
  var currentRoom = null;
  var yaw = 0, pitch = 0;
  var vel = { x: 0, z: 0 };
  var pendingForward = 0;
  var keys = {};
  var joy = { active: false, id: null, x: 0, y: 0 };
  var drag = null;
  var transitioning = false;
  var cool = 0;                   // trigger cooldown after arrival (s)
  var modalWork = null;
  var modalOpen = false, helpOpen = false, listOpen = false;
  var maxAniso = 4;
  var lastHover = 0;

  /* ───────────────────────── 4. CANVAS HELPERS ───────────────────────── */
  function cnv(w, h) { var c = document.createElement('canvas'); c.width = w; c.height = h; return c; }
  function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
  /** letter-spaced text drawing (manual, works everywhere) */
  function drawSpaced(ctx, text, x, y, spacing, align) {
    var chars = Array.from(String(text));
    var widths = [], total = 0, i;
    for (i = 0; i < chars.length; i++) { var w = ctx.measureText(chars[i]).width; widths.push(w); total += w; }
    total += spacing * Math.max(0, chars.length - 1);
    var cx = align === 'center' ? x - total / 2 : (align === 'right' ? x - total : x);
    ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic';
    for (i = 0; i < chars.length; i++) { ctx.fillText(chars[i], cx, y); cx += widths[i] + spacing; }
    return total;
  }

  function wrapWords(ctx, text, maxW, maxLines) {
    var words = String(text).split(/\s+/).filter(Boolean);
    var lines = [], cur = '';
    function pushWord(word) {
      var test = cur ? cur + ' ' + word : word;
      if (ctx.measureText(test).width <= maxW) { cur = test; return; }
      if (cur) { lines.push(cur); cur = ''; }
      if (ctx.measureText(word).width <= maxW) { cur = word; return; }
      // break a very long token by character
      var chunk = '';
      Array.from(word).forEach(function (ch) {
        if (ctx.measureText(chunk + ch).width > maxW && chunk) { lines.push(chunk); chunk = ''; }
        chunk += ch;
      });
      cur = chunk;
    }
    words.forEach(pushWord);
    if (cur) lines.push(cur);
    if (maxLines && lines.length > maxLines) {
      lines = lines.slice(0, maxLines);
      var last = lines[maxLines - 1];
      while (last.length > 1 && ctx.measureText(last + '…').width > maxW) last = last.slice(0, -1);
      lines[maxLines - 1] = last + '…';
    }
    return lines;
  }

  /* ───────────────────────── 5. PROCEDURAL TEXTURES ───────────────────────── */
  var texCache = {};
  var wallTexBase = null, woodTexBase = null, glowTex = null, coneTex = null, doorGradTex = null;

  function makeWallTex() {
    var c = cnv(512, 512), x = c.getContext('2d'), i;
    x.fillStyle = '#1d1713'; x.fillRect(0, 0, 512, 512);
    var g = x.createLinearGradient(0, 0, 0, 512);
    g.addColorStop(0, 'rgba(255,220,180,.05)'); g.addColorStop(.55, 'rgba(0,0,0,0)'); g.addColorStop(1, 'rgba(0,0,0,.24)');
    x.fillStyle = g; x.fillRect(0, 0, 512, 512);
    for (i = 0; i < 9000; i++) {
      var s = Math.random() * 2 + .4;
      x.fillStyle = (Math.random() < .5 ? 'rgba(255,225,190,' : 'rgba(0,0,0,') + (Math.random() * .055).toFixed(3) + ')';
      x.fillRect(Math.random() * 512, Math.random() * 512, s, s);
    }
    for (i = 0; i < 26; i++) {
      var gx = Math.random() * 512, gy = Math.random() * 512, rad = 50 + Math.random() * 100;
      var rg = x.createRadialGradient(gx, gy, 0, gx, gy, rad);
      rg.addColorStop(0, (Math.random() < .5 ? 'rgba(255,215,170,.04)' : 'rgba(0,0,0,.05)')); rg.addColorStop(1, 'rgba(0,0,0,0)');
      x.fillStyle = rg; x.fillRect(gx - rad, gy - rad, rad * 2, rad * 2);
    }
    var t = new THREE.CanvasTexture(c);
    t.wrapS = t.wrapT = THREE.RepeatWrapping; t.encoding = THREE.sRGBEncoding; t.anisotropy = 4;
    return t;
  }

  function makeWoodTex() {
    var W = 1024, H = 1024, c = cnv(W, H), x = c.getContext('2d'), i, j;
    var tones = ['#33251a', '#2c1f16', '#3a2a1d', '#2f2218', '#281d14', '#39291c', '#2e2117', '#35261a'];
    var cols = 8, cw = W / cols;
    for (i = 0; i < cols; i++) {
      x.fillStyle = tones[i % tones.length]; x.fillRect(i * cw, 0, cw + 1, H);
      // grain streaks
      for (j = 0; j < 70; j++) {
        var gx = i * cw + Math.random() * cw, len = 120 + Math.random() * 500, y0 = Math.random() * H;
        x.strokeStyle = (Math.random() < .5 ? 'rgba(255,210,160,' : 'rgba(0,0,0,') + (Math.random() * .07 + .015).toFixed(3) + ')';
        x.lineWidth = Math.random() * 1.6 + .4;
        x.beginPath(); x.moveTo(gx, y0);
        x.bezierCurveTo(gx + Math.random() * 6 - 3, y0 + len * .33, gx + Math.random() * 6 - 3, y0 + len * .66, gx, y0 + len);
        x.stroke();
      }
      // horizontal joint
      var jy = Math.random() * H;
      x.fillStyle = 'rgba(0,0,0,.38)'; x.fillRect(i * cw, jy, cw, 2);
      // seams
      x.fillStyle = 'rgba(0,0,0,.5)'; x.fillRect(i * cw, 0, 2, H);
      x.fillStyle = 'rgba(255,220,180,.045)'; x.fillRect(i * cw + 2, 0, 1.5, H);
    }
    // soft sheen variation
    var sh = x.createLinearGradient(0, 0, W, H);
    sh.addColorStop(0, 'rgba(255,220,170,.05)'); sh.addColorStop(.5, 'rgba(0,0,0,0)'); sh.addColorStop(1, 'rgba(0,0,0,.12)');
    x.fillStyle = sh; x.fillRect(0, 0, W, H);
    var t = new THREE.CanvasTexture(c);
    t.wrapS = t.wrapT = THREE.RepeatWrapping; t.encoding = THREE.sRGBEncoding; t.anisotropy = 8;
    return t;
  }

  function makeGlowTex() {
    var c = cnv(256, 256), x = c.getContext('2d');
    var g = x.createRadialGradient(128, 128, 0, 128, 128, 128);
    g.addColorStop(0, 'rgba(255,218,166,.95)'); g.addColorStop(.32, 'rgba(255,196,126,.42)');
    g.addColorStop(.68, 'rgba(255,168,96,.10)'); g.addColorStop(1, 'rgba(255,150,80,0)');
    x.fillStyle = g; x.fillRect(0, 0, 256, 256);
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; return t;
  }

  function makeConeTex() {
    var W = 64, H = 128, c = cnv(W, H), x = c.getContext('2d');
    var img = x.createImageData(W, H), d = img.data;
    for (var py = 0; py < H; py++) {
      var v = 1 - py / (H - 1);           // 1 at top (apex) → 0 at bottom
      var vert = Math.pow(v, 1.7);
      for (var px = 0; px < W; px++) {
        var u = px / (W - 1);
        var horiz = 0.22 + 0.78 * Math.pow(Math.sin(Math.PI * u), 1.8);
        var a = Math.max(0, Math.min(1, vert * horiz));
        var k = (py * W + px) * 4;
        d[k] = 255; d[k + 1] = 212; d[k + 2] = 152; d[k + 3] = Math.round(a * 255);
      }
    }
    x.putImageData(img, 0, 0);
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; return t;
  }

  function makeDoorGradTex() {
    var c = cnv(64, 256), x = c.getContext('2d');
    var g = x.createLinearGradient(0, 256, 0, 0);
    g.addColorStop(0, 'rgba(255,208,150,.62)'); g.addColorStop(.35, 'rgba(255,190,125,.26)'); g.addColorStop(.75, 'rgba(255,175,110,.06)'); g.addColorStop(1, 'rgba(255,170,100,0)');
    x.fillStyle = g; x.fillRect(0, 0, 64, 256);
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; return t;
  }

  function makeTitleTex() {
    var c = cnv(2400, 1200), x = c.getContext('2d');
    x.textBaseline = 'alphabetic';
    x.fillStyle = 'rgba(201,164,110,.95)'; x.font = '600 30px ' + FONT;
    drawSpaced(x, 'MOTF ARCHIVE', 1200, 148, 16, 'center');
    x.save(); x.shadowColor = 'rgba(255,196,128,.4)'; x.shadowBlur = 56;
    x.fillStyle = '#f4e9d7'; x.font = '700 430px ' + FONT;
    drawSpaced(x, 'MOTF', 1200, 592, 84, 'center');
    x.restore();
    x.fillStyle = 'rgba(201,164,110,.6)'; x.fillRect(1200 - 270, 646, 540, 2);
    x.fillStyle = '#e7d9c3'; x.font = '500 104px ' + FONT;
    drawSpaced(x, 'CHOREOGRAPHY MUSEUM', 1200, 792, 30, 'center');
    x.fillStyle = '#dccbb5'; x.font = '400 152px ' + FONT;
    drawSpaced(x, '2021 — 2026', 1200, 980, 22, 'center');
    x.fillStyle = 'rgba(201,164,110,.88)'; x.font = '600 28px ' + FONT;
    drawSpaced(x, ALL_COUNT + ' WORKS · 6 GALLERIES', 1200, 1108, 9, 'center');
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; t.anisotropy = 8;
    return t;
  }

  function makeYearSignTex(year, count) {
    var c = cnv(1024, 512), x = c.getContext('2d');
    x.shadowColor = 'rgba(255,200,135,.5)'; x.shadowBlur = 34;
    x.fillStyle = '#c9a46e'; x.font = '600 30px ' + FONT;
    drawSpaced(x, 'GALLERY', 512, 80, 16, 'center');
    x.fillStyle = '#f6ebd9'; x.font = '700 292px ' + FONT;
    drawSpaced(x, String(year), 512, 352, 8, 'center');
    x.shadowBlur = 0;
    x.fillStyle = '#dccbb5'; x.font = '500 34px ' + FONT;
    drawSpaced(x, count + ' WORKS · 전시관', 512, 460, 6, 'center');
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; t.anisotropy = 4;
    return t;
  }

  function makeEndLabelTex(year, count) {
    var c = cnv(1400, 280), x = c.getContext('2d');
    x.fillStyle = '#c9a46e'; x.font = '600 26px ' + FONT;
    drawSpaced(x, 'MOTF ARCHIVE', 700, 70, 14, 'center');
    x.fillStyle = 'rgba(201,164,110,.5)'; x.fillRect(700 - 200, 104, 400, 2);
    x.fillStyle = '#e8dac4'; x.font = '500 84px ' + FONT;
    drawSpaced(x, year + ' · ' + count + ' WORKS', 700, 200, 10, 'center');
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; t.anisotropy = 4;
    return t;
  }

  function makeFloorDecalTex(year) {
    var c = cnv(1024, 512), x = c.getContext('2d');
    x.fillStyle = '#e9d8bd'; x.font = '700 330px ' + FONT;
    drawSpaced(x, String(year), 512, 360, 14, 'center');
    x.fillStyle = 'rgba(201,164,110,.9)'; x.font = '600 30px ' + FONT;
    drawSpaced(x, 'MOTF CHOREOGRAPHY MUSEUM', 512, 452, 10, 'center');
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; t.anisotropy = 8;
    return t;
  }

  function makeLobbyDoorLabelTex() {
    var c = cnv(512, 128), x = c.getContext('2d');
    x.fillStyle = '#e6d6bd'; x.font = '600 40px ' + FONT;
    drawSpaced(x, '←  로비로', 256, 78, 6, 'center');
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; return t;
  }

  function makePlaqueTex(work) {
    var W = 768, H = 210, c = cnv(W, H), x = c.getContext('2d');
    var g = x.createLinearGradient(0, 0, 0, H);
    g.addColorStop(0, '#1b1511'); g.addColorStop(1, '#0c0a08');
    x.fillStyle = g; x.fillRect(0, 0, W, H);
    // gold hairline
    x.fillStyle = 'rgba(206,170,118,.95)'; x.fillRect(0, 0, W, 3);
    x.fillStyle = 'rgba(255,235,205,.05)'; x.fillRect(0, 3, W, 1);
    // kicker
    var kicker = 'MOTF ARCHIVE · ' + work.year + ' · NO. ' + (work.no < 10 ? '0' + work.no : work.no);
    x.fillStyle = '#b79a74'; x.font = '600 16px ' + FONT;
    drawSpaced(x, kicker, 24, 40, 2.4, 'left');

    // main text: "아티스트 : 곡 명"
    var maxW = 720, sizes = [46, 42, 38, 34, 30], lines = null, px = 30, i, k;
    for (i = 0; i < sizes.length; i++) {
      px = sizes[i]; x.font = '700 ' + px + 'px ' + FONT;
      if (x.measureText(work.displayName).width <= maxW) { lines = [work.displayName]; break; }
    }
    if (!lines) {
      var sep = work.displayName.indexOf(' : ');
      var artistPart = sep > 0 ? work.displayName.slice(0, sep + 2) : '', titlePart = sep > 0 ? work.displayName.slice(sep + 3) : work.displayName;
      var cand = [40, 36, 32, 30, 28];
      for (k = 0; k < cand.length; k++) {
        px = cand[k]; x.font = '700 ' + px + 'px ' + FONT;
        if (artistPart && x.measureText(artistPart).width <= maxW) {
          var tl = wrapWords(x, titlePart, maxW, 2);
          if (tl.length <= 2) { lines = [artistPart].concat(tl); break; }
        }
      }
      if (!lines) { px = 30; x.font = '700 ' + px + 'px ' + FONT; lines = wrapWords(x, work.displayName, maxW, 3); }
    }
    x.font = '700 ' + px + 'px ' + FONT; x.fillStyle = '#f2e7d5';
    var ys = lines.length === 1 ? [132] : (lines.length === 2 ? [102, 154] : [86, 124, 162]);
    for (i = 0; i < lines.length; i++) x.fillText(lines[i], 24, ys[i]);

    // footer
    x.font = '600 13px ' + FONT; x.fillStyle = 'rgba(232,214,186,.42)';
    drawSpaced(x, 'MOTF', 24, 190, 3, 'left');
    x.font = '600 14px ' + FONT;
    if (work.youtubeId) {
      x.fillStyle = '#c9a46e';
      drawSpaced(x, 'YOUTUBE', W - 44, 190, 2.2, 'right');
      drawSpaced(x, '↗', W - 28, 190, 1, 'right');
    } else {
      x.fillStyle = '#c9a46e';
      drawSpaced(x, '링크 미확인 · 검색', W - 24, 190, 1.8, 'right');
    }
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; t.anisotropy = 8;
    return t;
  }

  function makeFallbackTex(work) {
    var W = 480, H = 270, c = cnv(W, H), x = c.getContext('2d');
    var g = x.createRadialGradient(W / 2, H * .42, 10, W / 2, H * .5, W * .72);
    g.addColorStop(0, '#251c14'); g.addColorStop(.6, '#130f0b'); g.addColorStop(1, '#090706');
    x.fillStyle = g; x.fillRect(0, 0, W, H);
    // faint big year
    x.fillStyle = 'rgba(201,164,110,.11)'; x.font = '700 150px ' + FONT;
    drawSpaced(x, String(work.year), W / 2, 178, 8, 'center');
    // vignette
    var vg = x.createRadialGradient(W / 2, H / 2, H * .2, W / 2, H / 2, W * .62);
    vg.addColorStop(0, 'rgba(0,0,0,0)'); vg.addColorStop(1, 'rgba(0,0,0,.45)');
    x.fillStyle = vg; x.fillRect(0, 0, W, H);
    // name
    x.font = '600 21px ' + FONT; x.fillStyle = '#efe3d0';
    var lines = wrapWords(x, work.displayName, W - 64, 2);
    var sy = H / 2 + 10 - (lines.length - 1) * 14;
    for (var i = 0; i < lines.length; i++) {
      var w = x.measureText(lines[i]).width;
      x.fillText(lines[i], (W - w) / 2, sy + i * 28);
    }
    // label
    x.font = '600 11px ' + FONT; x.fillStyle = '#c9a46e';
    drawSpaced(x, work.youtubeId ? 'YOUTUBE' : '링크 미확인 · 검색', W / 2, H - 22, 2.4, 'center');
    var t = new THREE.CanvasTexture(c); t.encoding = THREE.sRGBEncoding; t.anisotropy = 4;
    return t;
  }

  /* ───────────────────────── 6. THREE SETUP ───────────────────────── */
  var GEO, MAT;

  function initThree() {
    try {
      renderer = new THREE.WebGLRenderer({ canvas: canvas, antialias: true, powerPreference: 'high-performance' });
    } catch (e) { renderer = null; }
    if (!renderer) { showFallback(); return false; }
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setSize(window.innerWidth, window.innerHeight, false);
    renderer.outputEncoding = THREE.sRGBEncoding;
    maxAniso = Math.min(8, renderer.capabilities.getMaxAnisotropy ? renderer.capabilities.getMaxAnisotropy() : 4);

    scene = new THREE.Scene();
    scene.background = new THREE.Color(0x070504);
    scene.fog = new THREE.FogExp2(0x090605, 0.014);

    camera = new THREE.PerspectiveCamera(62, window.innerWidth / window.innerHeight, 0.05, 500);
    camera.rotation.order = 'YXZ';

    wallTexBase = makeWallTex();
    woodTexBase = makeWoodTex();
    glowTex = makeGlowTex();
    coneTex = makeConeTex();
    doorGradTex = makeDoorGradTex();

    GEO = {
      glow: new THREE.PlaneGeometry(1, 1),
      cone: new THREE.ConeGeometry(1.9, 2.9, 40, 1, true),
      bulb: new THREE.SphereGeometry(0.075, 12, 8),
      fixture: new THREE.CylinderGeometry(0.11, 0.09, 0.2, 16),
      barH: new THREE.BoxGeometry(FRAME_W, 0.1, 0.11),
      barV: new THREE.BoxGeometry(0.1, FRAME_H - 0.2, 0.11),
      matBoard: new THREE.PlaneGeometry(FRAME_W - 0.2, FRAME_H - 0.2),
      art: new THREE.PlaneGeometry(FRAME_W - 0.44, (FRAME_W - 0.44) * 9 / 16),
      plaquePlate: new THREE.BoxGeometry(PLAQUE_W + 0.1, PLAQUE_H + 0.09, 0.035),
      plaque: new THREE.PlaneGeometry(PLAQUE_W, PLAQUE_H),
      hit: new THREE.PlaneGeometry(FRAME_W + 0.5, FRAME_H + 0.95),
      unitPlane: new THREE.PlaneGeometry(1, 1),
      benchLeg: new THREE.BoxGeometry(0.5, 0.4, 0.08)
    };

    MAT = {
      frame: new THREE.MeshStandardMaterial({ color: 0x241c15, metalness: 0.5, roughness: 0.45 }),
      matBoard: new THREE.MeshStandardMaterial({ color: 0xbcb09c, roughness: 0.95, emissive: 0x3b3226, emissiveIntensity: 0.55 }),
      plaquePlate: new THREE.MeshStandardMaterial({ color: 0x0c0a08, metalness: 0.35, roughness: 0.5 }),
      glow: new THREE.MeshBasicMaterial({ map: glowTex, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.42 }),
      cone: new THREE.MeshBasicMaterial({ map: coneTex, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.34, side: THREE.DoubleSide }),
      fixture: new THREE.MeshStandardMaterial({ color: 0x1b1611, metalness: 0.6, roughness: 0.4 }),
      bulb: new THREE.MeshBasicMaterial({ color: 0xffe3b9 }),
      void: new THREE.MeshBasicMaterial({ color: 0x050403 }),
      edge: new THREE.MeshBasicMaterial({ color: 0xe0b781 }),
      doorGrad: new THREE.MeshBasicMaterial({ map: doorGradTex, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.9 }),
      ceiling: new THREE.MeshStandardMaterial({ color: 0x0e0b09, roughness: 0.95 }),
      trim: new THREE.MeshStandardMaterial({ color: 0x6b5539, metalness: 0.6, roughness: 0.45 }),
      hit: new THREE.MeshBasicMaterial({ transparent: true, opacity: 0, depthWrite: false, colorWrite: false }),
      benchWood: new THREE.MeshStandardMaterial({ color: 0x3d2a1a, roughness: 0.5, metalness: 0.06 }),
      benchLeg: new THREE.MeshStandardMaterial({ color: 0x100d0a, roughness: 0.75, metalness: 0.05 })
    };
    return true;
  }

  function showFallback() {
    elFallback.hidden = false;
    $('fallbackList').addEventListener('click', function () { elFallback.hidden = true; openList(); });
    elLoader.classList.add('done');
  }

  function wallMat(w, h, rx, ry) {
    var t = wallTexBase.clone(); t.needsUpdate = true; t.repeat.set(rx, ry);
    return new THREE.MeshStandardMaterial({ map: t, roughness: 0.96, metalness: 0.0 });
  }
  function floorMat(w, l) {
    var t = woodTexBase.clone(); t.needsUpdate = true; t.repeat.set(w / 7.5, l / 7.5);
    return new THREE.MeshStandardMaterial({ map: t, roughness: 0.5, metalness: 0.06 });
  }
  function signMat(tex, opacity) {
    return new THREE.MeshBasicMaterial({ map: tex, transparent: true, depthWrite: false, opacity: opacity === undefined ? 1 : opacity });
  }
  function additivePlane(w, h, opacity) {
    var m = new THREE.MeshBasicMaterial({ map: glowTex, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: opacity });
    var p = new THREE.Mesh(GEO.unitPlane, m); p.scale.set(w, h, 1);
    return p;
  }

  /* ───────────────────────── 7. ROOM BUILDERS ───────────────────────── */
  function newRoom(key, label, fogDensity) {
    var g = new THREE.Group();
    scene.add(g);
    return { key: key, label: label, group: g, fogDensity: fogDensity, colliders: [], pickables: [], triggers: [], spawn: { x: 0, z: 0, yaw: 0 }, bench: null };
  }

  function addBench(room, x, z, len, alongX) {
    var g = new THREE.Group();
    // slim board seat + slab legs (modern gallery bench)
    var seat = new THREE.Mesh(new THREE.BoxGeometry(alongX ? len : 0.58, 0.075, alongX ? 0.58 : len), MAT.benchWood);
    seat.position.y = 0.455; g.add(seat);
    var apron = new THREE.Mesh(new THREE.BoxGeometry(alongX ? len * 0.86 : 0.06, 0.05, alongX ? 0.06 : len * 0.86), MAT.benchLeg);
    apron.position.y = 0.395; g.add(apron);
    for (var s = -1; s <= 1; s += 2) {
      var leg = new THREE.Mesh(new THREE.BoxGeometry(alongX ? 0.07 : 0.54, 0.4, alongX ? 0.54 : 0.07), MAT.benchLeg);
      if (alongX) leg.position.set(s * (len / 2 - 0.32), 0.2, 0);
      else leg.position.set(0, 0.2, s * (len / 2 - 0.32));
      g.add(leg);
    }
    g.position.set(x, 0, z);
    room.group.add(g);
    if (alongX) room.colliders.push({ minX: x - len / 2, maxX: x + len / 2, minZ: z - 0.29, maxZ: z + 0.29 });
    else room.colliders.push({ minX: x - 0.29, maxX: x + 0.29, minZ: z - len / 2, maxZ: z + len / 2 });
  }

  function addPool(room, x, z, size, opacity, y) {
    var p = additivePlane(size, size, opacity);
    p.rotation.x = -Math.PI / 2;
    p.position.set(x, y === undefined ? 0.016 : y, z);
    p.renderOrder = 1;
    room.group.add(p);
  }

  function buildPortal(room, year, pz, side) {
    var count = BY_YEAR[year].length;
    var g = new THREE.Group();
    var x = side === 'left' ? -LOBBY.hx + 0.03 : LOBBY.hx - 0.03;
    g.position.set(x, 0, pz);
    g.rotation.y = side === 'left' ? Math.PI / 2 : -Math.PI / 2;

    // halo
    var halo = additivePlane(4.4, 5.0, 0.34); halo.position.set(0, 2.15, 0.012); g.add(halo);
    // door void
    var v = new THREE.Mesh(new THREE.PlaneGeometry(2.7, 3.55), MAT.void); v.position.set(0, 1.775, 0.03); g.add(v);
    // light inside doorway
    var grad = new THREE.Mesh(new THREE.PlaneGeometry(2.5, 3.3), MAT.doorGrad); grad.position.set(0, 1.7, 0.042); g.add(grad);
    // glowing frame
    var edgeL = new THREE.Mesh(new THREE.BoxGeometry(0.05, 3.6, 0.07), MAT.edge); edgeL.position.set(-1.375, 1.8, 0.05); g.add(edgeL);
    var edgeR = edgeL.clone(); edgeR.position.x = 1.375; g.add(edgeR);
    var edgeT = new THREE.Mesh(new THREE.BoxGeometry(2.8, 0.05, 0.07), MAT.edge); edgeT.position.set(0, 3.6, 0.05); g.add(edgeT);
    // floor threshold glow (kept clear of the baseboard)
    var thr = additivePlane(2.9, 1.15, 0.55); thr.rotation.x = -Math.PI / 2; thr.position.set(0, 0.024, 1.42); g.add(thr);
    // year sign
    var sign = new THREE.Mesh(new THREE.PlaneGeometry(3.1, 1.55), signMat(texCache['sign_' + year] || (texCache['sign_' + year] = makeYearSignTex(year, count))));
    sign.position.set(0, 4.65, 0.07); g.add(sign);
    // hit plane
    var hit = new THREE.Mesh(new THREE.PlaneGeometry(3.2, 5.9), MAT.hit); hit.position.set(0, 2.95, 0.09);
    hit.userData.portal = year; g.add(hit); room.pickables.push(hit);

    room.group.add(g);
    // trigger zone (world coords)
    if (side === 'left') room.triggers.push({ year: year, xMax: -LOBBY.hx + 0.86, xMin: -99, zMin: pz - 1.3, zMax: pz + 1.3 });
    else room.triggers.push({ year: year, xMin: LOBBY.hx - 0.86, xMax: 99, zMin: pz - 1.3, zMax: pz + 1.3 });
  }

  function buildLobby() {
    if (rooms.lobby) return rooms.lobby;
    var room = newRoom('lobby', '로비 · LOBBY', 0.017);
    room.group.visible = false;
    var W = LOBBY.hx * 2, D = LOBBY.hz * 2, H = LOBBY.h;

    var floor = new THREE.Mesh(new THREE.PlaneGeometry(W + 0.6, D + 0.6), floorMat(W, D));
    floor.rotation.x = -Math.PI / 2; room.group.add(floor);

    var ceil = new THREE.Mesh(new THREE.PlaneGeometry(W, D), MAT.ceiling);
    ceil.rotation.x = Math.PI / 2; ceil.position.y = H; room.group.add(ceil);

    // walls
    var back = new THREE.Mesh(new THREE.PlaneGeometry(W, H), wallMat(W, H, W / 5, H / 5));
    back.position.set(0, H / 2, -LOBBY.hz); room.group.add(back);
    var front = new THREE.Mesh(new THREE.PlaneGeometry(W, H), wallMat(W, H, W / 5, H / 5));
    front.position.set(0, H / 2, LOBBY.hz); front.rotation.y = Math.PI; room.group.add(front);
    var left = new THREE.Mesh(new THREE.PlaneGeometry(D, H), wallMat(W, H, D / 5, H / 5));
    left.position.set(-LOBBY.hx, H / 2, 0); left.rotation.y = Math.PI / 2; room.group.add(left);
    var right = new THREE.Mesh(new THREE.PlaneGeometry(D, H), wallMat(W, H, D / 5, H / 5));
    right.position.set(LOBBY.hx, H / 2, 0); right.rotation.y = -Math.PI / 2; room.group.add(right);

    // baseboards
    function trim(w, x, z, ry) {
      var m = new THREE.Mesh(new THREE.BoxGeometry(w, 0.14, 0.05), MAT.trim);
      m.position.set(x, 0.07, z); m.rotation.y = ry || 0; room.group.add(m);
    }
    trim(W, 0, -LOBBY.hz + 0.035, 0); trim(W, 0, LOBBY.hz - 0.035, 0);
    trim(D, -LOBBY.hx + 0.035, 0, Math.PI / 2); trim(D, LOBBY.hx - 0.035, 0, Math.PI / 2);

    // title wall
    var title = new THREE.Mesh(new THREE.PlaneGeometry(11.6, 5.8), signMat(texCache.title || (texCache.title = makeTitleTex())));
    title.position.set(0, 3.78, -LOBBY.hz + 0.06); room.group.add(title);
    // soft backlight behind title
    var tb = additivePlane(15, 8, 0.16); tb.position.set(0, 3.7, -LOBBY.hz + 0.03); room.group.add(tb);

    // portals
    var layout = [
      { year: 2026, side: 'left', z: -5.4 }, { year: 2025, side: 'left', z: 0 }, { year: 2024, side: 'left', z: 5.4 },
      { year: 2023, side: 'right', z: -5.4 }, { year: 2022, side: 'right', z: 0 }, { year: 2021, side: 'right', z: 5.4 }
    ];
    layout.forEach(function (p) { buildPortal(room, p.year, p.z, p.side); addPool(room, p.side === 'left' ? -LOBBY.hx + 1.9 : LOBBY.hx - 1.9, p.z, 4.2, 0.2); });

    // floor glow in front of title wall & entrance
    addPool(room, 0, -LOBBY.hz + 2.6, 10, 0.17);
    addPool(room, 0, 2.0, 11, 0.14);

    // ceiling bulbs & tracks
    var bulbs = [[-5.6, -4.6], [5.6, -4.6], [-5.6, 3.6], [5.6, 3.6], [0, -1.2], [0, 5.6]];
    bulbs.forEach(function (b) {
      var bulb = new THREE.Mesh(GEO.bulb, MAT.bulb); bulb.position.set(b[0], H - 0.14, b[1]); room.group.add(bulb);
      var fx = new THREE.Mesh(GEO.fixture, MAT.fixture); fx.position.set(b[0], H - 0.1, b[1]); room.group.add(fx);
      addPool(room, b[0], b[1], 6.4, 0.13);
    });

    // benches
    addBench(room, 0, 0.6, 3.4, true);
    addBench(room, -6.4, 6.8, 2.2, true);
    addBench(room, 6.4, 6.8, 2.2, true);

    // lights
    room.group.add(new THREE.HemisphereLight(0xffe2c2, 0x1a120c, 0.95));
    var p1 = new THREE.PointLight(0xffd0a0, 0.9, 34, 1); p1.position.set(0, H - 1.2, -2); room.group.add(p1);
    var p2 = new THREE.PointLight(0xffc890, 0.6, 26, 1); p2.position.set(0, H - 1.2, 6); room.group.add(p2);

    room.spawn = { x: 0, z: 7.4, yaw: 0 };
    room.bounds = { minX: -LOBBY.hx + 0.55, maxX: LOBBY.hx - 0.55, minZ: -LOBBY.hz + 0.55, maxZ: LOBBY.hz - 0.7 };
    rooms.lobby = room;
    return room;
  }

  function loadThumbFor(work) {
    if (!work.youtubeId) return;
    var loader = new THREE.TextureLoader(); loader.setCrossOrigin('anonymous');
    var apply = function (tex, crop) {
      var im = tex.image;
      if (im && im.naturalWidth && im.naturalWidth < 320) { tex.dispose(); return; }   // YouTube's grey 120x90 placeholder
      tex.encoding = THREE.sRGBEncoding; tex.anisotropy = maxAniso; tex.generateMipmaps = true;
      tex.minFilter = THREE.LinearMipmapLinearFilter; tex.magFilter = THREE.LinearFilter;
      if (crop) { tex.repeat.set(1, 0.75); tex.offset.set(0, 0.125); tex.wrapS = tex.wrapT = THREE.ClampToEdgeWrapping; }
      if (work._mat) {
        work._mat.map = tex; work._mat.needsUpdate = true;
        if (work._placeholder) { work._placeholder.dispose(); work._placeholder = null; }
      }
      work._thumbTex = tex;
    };
    var fallback = function () {
      loader.load('https://i.ytimg.com/vi/' + work.youtubeId + '/hqdefault.jpg', function (tex) { apply(tex, true); }, undefined, function () { /* keep placeholder */ });
    };
    loader.load('https://i.ytimg.com/vi/' + work.youtubeId + '/maxresdefault.jpg', function (tex) {
      var im = tex.image;
      if (im && im.naturalWidth && im.naturalWidth < 600) { tex.dispose(); fallback(); return; }
      apply(tex, false);
    }, undefined, fallback);
  }

  function buildFrame(room, work, wx, wz, rotY, nx, nz) {
    var g = new THREE.Group();
    g.position.set(wx, FRAME_Y, wz); g.rotation.y = rotY;

    // wall glow behind the frame
    var glow = new THREE.Mesh(GEO.glow, MAT.glow);
    glow.scale.set(FRAME_W + 2.1, FRAME_H + 1.9, 1); glow.position.set(0, 0, 0.012); g.add(glow);

    // frame bars
    var top = new THREE.Mesh(GEO.barH, MAT.frame); top.position.set(0, FRAME_H / 2 - 0.05, 0.06); g.add(top);
    var bot = new THREE.Mesh(GEO.barH, MAT.frame); bot.position.set(0, -FRAME_H / 2 + 0.05, 0.06); g.add(bot);
    var lft = new THREE.Mesh(GEO.barV, MAT.frame); lft.position.set(-FRAME_W / 2 + 0.05, 0, 0.06); g.add(lft);
    var rgt = new THREE.Mesh(GEO.barV, MAT.frame); rgt.position.set(FRAME_W / 2 - 0.05, 0, 0.06); g.add(rgt);

    // mat board
    var mb = new THREE.Mesh(GEO.matBoard, MAT.matBoard); mb.position.set(0, 0, 0.022); g.add(mb);

    // artwork (placeholder → real thumbnail)
    var ph = makeFallbackTex(work); work._placeholder = ph;
    var artMat = new THREE.MeshBasicMaterial({ map: ph });
    var art = new THREE.Mesh(GEO.art, artMat); art.position.set(0, 0, 0.036); g.add(art);
    work._mat = artMat;

    // spotlight cone + fixture
    var cone = new THREE.Mesh(GEO.cone, MAT.cone); cone.position.set(0, 1.62, 0.62); g.add(cone);
    var fix = new THREE.Mesh(GEO.fixture, MAT.fixture); fix.position.set(0, 3.08, 0.56); g.add(fix);
    var bulb = new THREE.Mesh(GEO.bulb, MAT.bulb); bulb.position.set(0, 2.99, 0.56); g.add(bulb);

    // plaque (name plate)
    var plate = new THREE.Mesh(GEO.plaquePlate, MAT.plaquePlate); plate.position.set(0, PLAQUE_Y - FRAME_Y, 0.03); g.add(plate);
    var plaqueTex = makePlaqueTex(work);
    var plaque = new THREE.Mesh(GEO.plaque, new THREE.MeshBasicMaterial({ map: plaqueTex }));
    plaque.position.set(0, PLAQUE_Y - FRAME_Y, 0.05); g.add(plaque);

    // hit area (frame + plaque)
    var hit = new THREE.Mesh(GEO.hit, MAT.hit);
    hit.position.set(0, -0.503, 0.07);
    hit.userData.work = work; g.add(hit); room.pickables.push(hit);

    room.group.add(g);

    // where to stand to view this work
    work._roomKey = String(work.year);
    work._view = { room: String(work.year), x: wx + nx * 2.85, z: wz + nz * 2.85, yaw: Math.atan2(nx, nz), pitch: 0.22 };
  }

  function buildGallery(year) {
    var key = String(year);
    if (rooms[key]) return rooms[key];
    var works = BY_YEAR[year] || [];
    var N = works.length;
    var idx = YEARS.indexOf(year);
    var ox = 44 + idx * 42;
    var z0 = Z0;
    var M = Math.max(0, N - 1);
    var Lc = Math.ceil(M / 2), Rc = M - Lc;
    var L = FIRST_Z + (Math.max(1, Lc) - 1) * PITCH + 5.0;
    var zEnd = z0 - L;
    var midZ = (z0 + zEnd) / 2;

    var room = newRoom(key, year + '관 · ' + N + ' WORKS', 0.0105);
    room.year = year; room.ox = ox; room.z0 = z0; room.zEnd = zEnd; room.group.visible = false;

    // floor & ceiling
    var floor = new THREE.Mesh(new THREE.PlaneGeometry(HALF_W * 2 + 0.3, L + 0.3), floorMat(HALF_W * 2, L));
    floor.rotation.x = -Math.PI / 2; floor.position.set(ox, 0, midZ); room.group.add(floor);
    var ceil = new THREE.Mesh(new THREE.PlaneGeometry(HALF_W * 2, L), MAT.ceiling);
    ceil.rotation.x = Math.PI / 2; ceil.position.set(ox, WALL_H, midZ); room.group.add(ceil);

    // walls
    var wm1 = wallMat(L, WALL_H, L / 5, WALL_H / 5);
    var wl = new THREE.Mesh(new THREE.PlaneGeometry(L, WALL_H), wm1);
    wl.position.set(ox - HALF_W, WALL_H / 2, midZ); wl.rotation.y = Math.PI / 2; room.group.add(wl);
    var wr = new THREE.Mesh(new THREE.PlaneGeometry(L, WALL_H), wallMat(L, WALL_H, L / 5, WALL_H / 5));
    wr.position.set(ox + HALF_W, WALL_H / 2, midZ); wr.rotation.y = -Math.PI / 2; room.group.add(wr);
    var wend = new THREE.Mesh(new THREE.PlaneGeometry(HALF_W * 2, WALL_H), wallMat(HALF_W * 2, WALL_H, HALF_W * 2 / 5, WALL_H / 5));
    wend.position.set(ox, WALL_H / 2, zEnd); room.group.add(wend);
    var wfr = new THREE.Mesh(new THREE.PlaneGeometry(HALF_W * 2, WALL_H), wallMat(HALF_W * 2, WALL_H, HALF_W * 2 / 5, WALL_H / 5));
    wfr.position.set(ox, WALL_H / 2, z0); wfr.rotation.y = Math.PI; room.group.add(wfr);

    // baseboards
    var bbL = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.14, L), MAT.trim); bbL.position.set(ox - HALF_W + 0.035, 0.07, midZ); room.group.add(bbL);
    var bbR = bbL.clone(); bbR.position.x = ox + HALF_W - 0.035; room.group.add(bbR);
    var bbE = new THREE.Mesh(new THREE.BoxGeometry(HALF_W * 2, 0.14, 0.05), MAT.trim); bbE.position.set(ox, 0.07, zEnd + 0.035); room.group.add(bbE);
    var bbF = bbE.clone(); bbF.position.z = z0 - 0.035; room.group.add(bbF);

    // ceiling track lines (subtle)
    var trkGeo = new THREE.BoxGeometry(0.06, 0.05, L - 0.4);
    var trk = new THREE.Mesh(trkGeo, MAT.fixture); trk.position.set(ox - HALF_W + 0.42, WALL_H - 0.05, midZ); room.group.add(trk);
    var trk2 = trk.clone(); trk2.position.x = ox + HALF_W - 0.42; room.group.add(trk2);

    // frames — left wall
    for (var j = 0; j < Lc; j++) {
      var wz = z0 - FIRST_Z - j * PITCH;
      buildFrame(room, works[j], ox - HALF_W + 0.025, wz, Math.PI / 2, 1, 0);
    }
    // frames — right wall (walking back toward exit in ascending order)
    for (var k = 0; k < Rc; k++) {
      var wzk = z0 - FIRST_Z - (Rc - 1 - k) * PITCH;
      buildFrame(room, works[Lc + k], ox + HALF_W - 0.025, wzk, -Math.PI / 2, -1, 0);
    }
    // end wall — last work
    if (N > 0) buildFrame(room, works[N - 1], ox, zEnd + 0.025, 0, 0, 1);

    // end wall label above frame
    var endLabel = new THREE.Mesh(new THREE.PlaneGeometry(4.3, 0.86), signMat(texCache['end_' + year] || (texCache['end_' + year] = makeEndLabelTex(year, N))));
    endLabel.position.set(ox, 4.62, zEnd + 0.05); room.group.add(endLabel);

    // floor decal at entrance (big year)
    var decal = new THREE.Mesh(new THREE.PlaneGeometry(4.8, 2.4), signMat(texCache['decal_' + year] || (texCache['decal_' + year] = makeFloorDecalTex(year)), 0.16));
    decal.rotation.x = -Math.PI / 2; decal.position.set(ox, 0.018, z0 - 2.5); room.group.add(decal);

    // entrance door (front wall, facing inward)
    var dg = new THREE.Group(); dg.position.set(ox, 0, z0 - 0.025); dg.rotation.y = Math.PI;
    var dHalo = additivePlane(4.6, 5.2, 0.26); dHalo.position.set(0, 2.1, 0.012); dg.add(dHalo);
    var dVoid = new THREE.Mesh(new THREE.PlaneGeometry(1.95, 3.2), MAT.void); dVoid.position.set(0, 1.6, 0.03); dg.add(dVoid);
    var dGrad = new THREE.Mesh(new THREE.PlaneGeometry(1.8, 3.0), MAT.doorGrad); dGrad.position.set(0, 1.55, 0.042); dg.add(dGrad);
    var e1 = new THREE.Mesh(new THREE.BoxGeometry(0.05, 3.25, 0.07), MAT.edge); e1.position.set(-1.0, 1.62, 0.05); dg.add(e1);
    var e2 = e1.clone(); e2.position.x = 1.0; dg.add(e2);
    var e3 = new THREE.Mesh(new THREE.BoxGeometry(2.05, 0.05, 0.07), MAT.edge); e3.position.set(0, 3.25, 0.05); dg.add(e3);
    var dThr = additivePlane(2.5, 1.0, 0.5); dThr.rotation.x = -Math.PI / 2; dThr.position.set(0, 0.024, 1.45); dg.add(dThr);
    var dSign = new THREE.Mesh(new THREE.PlaneGeometry(3.4, 1.7), signMat(texCache['sign_' + year] || (texCache['sign_' + year] = makeYearSignTex(year, N))));
    dSign.position.set(0, 4.35, 0.07); dg.add(dSign);
    var dLabel = new THREE.Mesh(new THREE.PlaneGeometry(1.7, 0.42), signMat(texCache.doorLabel || (texCache.doorLabel = makeLobbyDoorLabelTex())));
    dLabel.position.set(0, 3.52, 0.07); dg.add(dLabel);
    var dHit = new THREE.Mesh(new THREE.PlaneGeometry(2.5, 4.8), MAT.hit); dHit.position.set(0, 2.4, 0.09);
    dHit.userData.goLobby = true; dg.add(dHit); room.pickables.push(dHit);
    room.group.add(dg);

    // benches & pools
    for (var b = 0; ; b++) {
      var bz = z0 - FIRST_Z - (3.4 + b * 7) * PITCH;
      if (bz < zEnd + 4.2) break;
      addBench(room, ox + (b % 2 === 0 ? 1.85 : -1.85), bz, 2.6, false);
    }
    for (var p = 0; ; p++) {
      var pz = z0 - 2.5 - p * 9.5;
      if (pz < zEnd + 2) break;
      addPool(room, ox, pz, 6.2, 0.12);
    }

    // lights
    room.group.add(new THREE.HemisphereLight(0xffe0bd, 0x15100b, 0.9));
    var camLight = new THREE.PointLight(0xffd2a2, 0.95, 20, 1); camLight.position.set(ox, 3.2, z0 - 2); room.group.add(camLight);
    room.camLight = camLight;

    room.spawn = { x: ox, z: z0 - 2.1, yaw: 0 };
    room.bounds = { minX: ox - HALF_W + 0.55, maxX: ox + HALF_W - 0.55, minZ: zEnd + 0.6, maxZ: z0 - 0.7 };
    rooms[key] = room;

    // thumbnail textures (async; placeholder shown until loaded)
    works.forEach(function (w) { loadThumbFor(w); });
    return room;
  }

  function getRoom(key) {
    if (key === 'lobby') return buildLobby();
    return buildGallery(Number(key));
  }

  /* ───────────────────────── 8. ROOM SWITCHING ───────────────────────── */
  function isOverlayOpen() { return modalOpen || listOpen || helpOpen; }

  function activateRoom(key, opts) {
    opts = opts || {};
    var room = getRoom(key);
    Object.keys(rooms).forEach(function (k) { rooms[k].group.visible = (k === key); });
    currentRoom = room;
    scene.fog.density = room.fogDensity;
    camera.position.set(opts.x !== undefined ? opts.x : room.spawn.x, EYE, opts.z !== undefined ? opts.z : room.spawn.z);
    yaw = opts.yaw !== undefined ? opts.yaw : room.spawn.yaw;
    pitch = opts.pitch !== undefined ? opts.pitch : 0;
    vel.x = 0; vel.z = 0; pendingForward = 0;
    cool = 0.5;
    elRoomTag.textContent = room.label;
    elSelect.value = key;
  }

  function goTo(key, opts) {
    if (transitioning) return;
    if (!rooms[key] && key === 'lobby') { /* built below */ }
    transitioning = true;
    elFade.classList.add('on');
    setTimeout(function () {
      activateRoom(key, opts);
      if (window.innerWidth && renderer) { camera.rotation.y = yaw; camera.rotation.x = pitch; }
      setTimeout(function () {
        elFade.classList.remove('on');
        transitioning = false;
        afterArrive(key);
      }, 120);
    }, 340);
  }

  function afterArrive(key) {
    if (key === 'lobby') {
      // nothing special
    } else {
      hintForGallery();
    }
  }

  function hintForGallery() { /* reserved */ }

  function enterYear(year) {
    if (!BY_YEAR[year]) return;
    goTo(String(year));
  }

  function returnToLobby(fromRoom) {
    var lobby = buildLobby();
    var t = null;
    if (fromRoom && fromRoom.year) {
      var year = fromRoom.year;
      for (var i = 0; i < lobby.triggers.length; i++) if (lobby.triggers[i].year === year) t = lobby.triggers[i];
    }
    if (t) {
      if (t.xMax < 0) goTo('lobby', { x: -LOBBY.hx + 2.8, z: (t.zMin + t.zMax) / 2, yaw: -Math.PI / 2 });
      else goTo('lobby', { x: LOBBY.hx - 2.8, z: (t.zMin + t.zMax) / 2, yaw: Math.PI / 2 });
    } else goTo('lobby');
  }

  /* ───────────────────────── 9. MOVEMENT & COLLISION ───────────────────────── */
  function collides(room, x, z) {
    var c = room.colliders;
    for (var i = 0; i < c.length; i++) {
      var b = c[i];
      if (x > b.minX - RADIUS && x < b.maxX + RADIUS && z > b.minZ - RADIUS && z < b.maxZ + RADIUS) return true;
    }
    return false;
  }

  function updateMovement(dt) {
    if (!currentRoom || transitioning) return;
    var paused = isOverlayOpen();
    var f = 0, s = 0;
    if (!paused) {
      if (keys.KeyW || keys.ArrowUp) f += 1;
      if (keys.KeyS || keys.ArrowDown) f -= 1;
      if (keys.KeyD || keys.ArrowRight) s += 1;
      if (keys.KeyA || keys.ArrowLeft) s -= 1;
      if (joy.active) { f += -joy.y; s += joy.x; }
    }
    var len = Math.hypot(f, s);
    if (len > 1) { f /= len; s /= len; }
    var run = (keys.ShiftLeft || keys.ShiftRight) ? 1.7 : 1;
    var speed = (currentRoom.key === 'lobby' ? 3.3 : 4.8) * run;
    var sinY = Math.sin(yaw), cosY = Math.cos(yaw);
    var tvx = (-sinY * f + cosY * s) * speed;
    var tvz = (-cosY * f - sinY * s) * speed;
    var k = Math.min(1, dt * 9);
    vel.x += (tvx - vel.x) * k; vel.z += (tvz - vel.z) * k;

    var px = camera.position.x, pz = camera.position.z;
    var nx = px + vel.x * dt, nz = pz + vel.z * dt;

    // scroll / wheel step
    if (Math.abs(pendingForward) > 0.001) {
      nx += -sinY * pendingForward; nz += -cosY * pendingForward;
      pendingForward *= Math.pow(0.0025, dt);
      if (Math.abs(pendingForward) < 0.002) pendingForward = 0;
    }

    var b = currentRoom.bounds;
    nx = clamp(nx, b.minX, b.maxX); nz = clamp(nz, b.minZ, b.maxZ);

    // axis-separated collision (slide along benches)
    if (!collides(currentRoom, nx, pz)) camera.position.x = nx; else vel.x = 0;
    if (!collides(currentRoom, camera.position.x, nz)) camera.position.z = nz; else vel.z = 0;

    if (currentRoom.camLight) currentRoom.camLight.position.set(camera.position.x, 3.1, camera.position.z);

    // triggers
    if (cool > 0) { cool -= dt; return; }
    if (paused) return;
    if (currentRoom.key === 'lobby') {
      var tr = currentRoom.triggers;
      for (var i = 0; i < tr.length; i++) {
        var t = tr[i];
        if (camera.position.x > t.xMin && camera.position.x < t.xMax && camera.position.z > t.zMin && camera.position.z < t.zMax) { enterYear(t.year); return; }
      }
    } else {
      if (Math.abs(camera.position.x - currentRoom.ox) < 1.0 && camera.position.z > currentRoom.z0 - 1.02) { returnToLobby(currentRoom); }
    }
  }

  /* ───────────────────────── 10. INPUT ───────────────────────── */
  function ndcFrom(clientX, clientY) {
    var r = canvas.getBoundingClientRect();
    return { x: ((clientX - r.left) / r.width) * 2 - 1, y: -((clientY - r.top) / r.height) * 2 + 1 };
  }
  var raycaster = new THREE.Raycaster();
  function pickAt(clientX, clientY) {
    if (!currentRoom) return null;
    var n = ndcFrom(clientX, clientY);
    raycaster.setFromCamera(new THREE.Vector2(n.x, n.y), camera);
    raycaster.far = 40;
    var hits = raycaster.intersectObjects(currentRoom.pickables, false);
    if (!hits.length) return null;
    return hits[0].object;
  }

  function showTooltip(text, x, y) {
    elTooltip.textContent = text;
    elTooltip.classList.add('on');
    var w = elTooltip.offsetWidth, h = elTooltip.offsetHeight;
    elTooltip.style.left = clamp(x + 16, 8, window.innerWidth - w - 8) + 'px';
    elTooltip.style.top = clamp(y + 18, 8, window.innerHeight - h - 8) + 'px';
  }
  function hideTooltip() { elTooltip.classList.remove('on'); }

  function handleClick(clientX, clientY) {
    if (transitioning || isOverlayOpen()) return;
    var obj = pickAt(clientX, clientY);
    if (!obj) return;
    var u = obj.userData;
    if (u.work) { openModal(u.work); return; }
    if (u.portal) { enterYear(u.portal); return; }
    if (u.goLobby) { returnToLobby(currentRoom); return; }
  }

  function bindInput() {
    // canvas pointer: drag rotates, short click selects
    canvas.addEventListener('pointerdown', function (e) {
      if (e.pointerType === 'mouse' && e.button !== 0) return;
      if (transitioning) return;
      drag = { id: e.pointerId, lastX: e.clientX, lastY: e.clientY, moved: 0, t: performance.now(), type: e.pointerType };
      try { canvas.setPointerCapture(e.pointerId); } catch (err) { /* noop */ }
      hideTooltip();
    });
    canvas.addEventListener('pointermove', function (e) {
      if (drag && e.pointerId === drag.id) {
        var dx = e.clientX - drag.lastX, dy = e.clientY - drag.lastY;
        drag.lastX = e.clientX; drag.lastY = e.clientY;
        drag.moved += Math.abs(dx) + Math.abs(dy);
        var sens = drag.type === 'touch' ? 0.0044 : 0.0031;
        yaw -= dx * sens; pitch -= dy * sens;
        pitch = clamp(pitch, -1.05, 1.05);
      } else if (e.pointerType === 'mouse' && e.buttons === 0) {
        var now = performance.now();
        if (now - lastHover > 70) {
          lastHover = now;
          if (!isOverlayOpen() && !transitioning) {
            var obj = pickAt(e.clientX, e.clientY);
            if (obj) {
              var u = obj.userData;
              canvas.style.cursor = 'pointer';
              if (u.work) showTooltip(u.work.displayName, e.clientX, e.clientY);
              else if (u.portal) showTooltip(u.portal + '관 · ' + BY_YEAR[u.portal].length + ' WORKS — 입장', e.clientX, e.clientY);
              else if (u.goLobby) showTooltip('로비로 돌아가기', e.clientX, e.clientY);
            } else { canvas.style.cursor = 'grab'; hideTooltip(); }
          }
        }
      }
    });
    function endDrag(e) {
      if (!drag || e.pointerId !== drag.id) return;
      var d = drag; drag = null;
      var dt = performance.now() - d.t;
      if (d.moved < 7 && dt < 550) {
        if (e.type === 'pointerup') handleClick(e.clientX, e.clientY);
      }
    }
    canvas.addEventListener('pointerup', endDrag);
    canvas.addEventListener('pointercancel', function (e) { if (drag && e.pointerId === drag.id) drag = null; });
    canvas.addEventListener('pointerleave', function () { if (drag && drag.type === 'mouse') { /* keep */ } hideTooltip(); });
    canvas.style.cursor = 'grab';

    // wheel: forward/back
    canvas.addEventListener('wheel', function (e) {
      if (isOverlayOpen()) return;
      e.preventDefault();
      var step = clamp(-e.deltaY * 0.0075, -1.6, 1.6);
      pendingForward += step;
    }, { passive: false });

    // keyboard
    window.addEventListener('keydown', function (e) {
      var t = e.target;
      if (t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.tagName === 'SELECT')) {
        if (e.code === 'Escape') t.blur();
        return;
      }
      if (e.code === 'Escape') {
        if (modalOpen) { closeModal(); return; }
        if (helpOpen) { toggleHelp(false); return; }
        if (listOpen) { closeList(); return; }
      }
      if (modalOpen) {
        if (e.code === 'ArrowLeft') { stepModal(-1); return; }
        if (e.code === 'ArrowRight') { stepModal(1); return; }
      }
      if (e.code === 'KeyM') { if (listOpen) closeList(); else if (!modalOpen) openList(); return; }
      if (e.code === 'Slash' || e.code === 'F1') { e.preventDefault(); toggleHelp(!helpOpen); return; }
      keys[e.code] = true;
      if (e.code === 'ArrowUp' || e.code === 'ArrowDown' || e.code === 'ArrowLeft' || e.code === 'ArrowRight' || e.code === 'Space') e.preventDefault();
    });
    window.addEventListener('keyup', function (e) { keys[e.code] = false; });
    window.addEventListener('blur', function () { keys = {}; joy.active = false; elKnob.style.transform = ''; });

    // joystick
    function joySet(e) {
      var r = elJoystick.querySelector('.joy-base').getBoundingClientRect();
      var cx = r.left + r.width / 2, cy = r.top + r.height / 2;
      var dx = e.clientX - cx, dy = e.clientY - cy;
      var max = r.width * 0.36;
      var len = Math.hypot(dx, dy);
      if (len > max) { dx = dx / len * max; dy = dy / len * max; len = max; }
      elKnob.style.transform = 'translate(' + dx.toFixed(1) + 'px,' + dy.toFixed(1) + 'px)';
      joy.x = dx / max; joy.y = dy / max;
    }
    elJoystick.addEventListener('pointerdown', function (e) {
      e.preventDefault(); e.stopPropagation();
      joy.active = true; joy.id = e.pointerId;
      try { elJoystick.setPointerCapture(e.pointerId); } catch (err) { /* noop */ }
      joySet(e);
    });
    elJoystick.addEventListener('pointermove', function (e) { if (joy.active && e.pointerId === joy.id) { e.preventDefault(); joySet(e); } });
    function joyEnd(e) {
      if (!joy.active || e.pointerId !== joy.id) return;
      joy.active = false; joy.id = null; joy.x = 0; joy.y = 0; elKnob.style.transform = '';
    }
    elJoystick.addEventListener('pointerup', joyEnd);
    elJoystick.addEventListener('pointercancel', joyEnd);

    window.addEventListener('resize', onResize);
    window.addEventListener('orientationchange', function () { setTimeout(onResize, 250); });
  }

  function onResize() {
    if (!renderer) return;
    var w = window.innerWidth, h = window.innerHeight;
    camera.aspect = w / h;
    camera.fov = (w / h) < 0.8 ? 74 : 62;
    camera.updateProjectionMatrix();
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setSize(w, h, false);
  }

  /* ───────────────────────── 11. UI: SELECT / HELP / HINT ───────────────────────── */
  function buildSelect() {
    var html = '<option value="lobby">로비 · LOBBY</option>';
    YEARS.forEach(function (y) { html += '<option value="' + y + '">' + y + '관 (' + BY_YEAR[y].length + ')</option>'; });
    elSelect.innerHTML = html;
    elSelect.addEventListener('change', function () {
      var v = elSelect.value;
      if (v === 'lobby') returnToLobby(currentRoom);
      else goTo(v);
    });
  }

  function toggleHelp(force) {
    helpOpen = force === undefined ? !helpOpen : !!force;
    elHelp.hidden = !helpOpen;
    if (helpOpen && listOpen === false) { /* keep */ }
  }

  /* ───────────────────────── 12. UI: LIST VIEW ───────────────────────── */
  var listBuilt = false, listFilterYear = 'all';

  function buildList() {
    if (listBuilt) return;
    listBuilt = true;
    var chips = '<button class="chip on" data-year="all" type="button">전체<span class="n">' + ALL_COUNT + '</span></button>';
    YEARS.forEach(function (y) {
      chips += '<button class="chip" data-year="' + y + '" type="button">' + y + '관<span class="n">' + BY_YEAR[y].length + '</span></button>';
    });
    elListChips.innerHTML = chips;
    elListChips.addEventListener('click', function (e) {
      var btn = e.target.closest('.chip'); if (!btn) return;
      listFilterYear = btn.getAttribute('data-year');
      Array.prototype.forEach.call(elListChips.querySelectorAll('.chip'), function (c) { c.classList.toggle('on', c === btn); });
      applyListFilter();
    });

    var html = '';
    WORKS.forEach(function (w) {
      var noStr = w.no < 10 ? '0' + w.no : String(w.no);
      var thumb;
      if (w.youtubeId) {
        thumb = '<img loading="lazy" decoding="async" alt="" src="https://i.ytimg.com/vi/' + w.youtubeId + '/maxresdefault.jpg" data-fb="https://i.ytimg.com/vi/' + w.youtubeId + '/hqdefault.jpg">';
      } else {
        thumb = '<div class="no-img"><span class="y">' + w.year + '</span><span class="t">' + esc(w.displayName) + '</span></div><span class="tag">링크 미확인 · 검색</span>';
      }
      html += '<button class="card" type="button" data-uid="' + esc(w.uid) + '" data-year="' + w.year + '" data-q="' + esc((w.displayName + ' ' + (w.channel || '')).toLowerCase()) + '">' +
        '<div class="thumb">' + thumb + '</div>' +
        '<div class="meta"><span class="no">' + w.year + ' · NO. ' + noStr + '</span><span class="name">' + esc(w.displayName) + '</span>' +
        (w.channel ? '<span class="ch">' + esc(w.channel) + '</span>' : '') + '</div></button>';
    });
    elListGrid.innerHTML = html;

    // image fallback (error delegation)
    elListGrid.addEventListener('error', function (e) {
      var img = e.target;
      if (img && img.tagName === 'IMG' && img.dataset.fb) {
        var fb = img.dataset.fb; img.dataset.fb = ''; img.src = fb;
      }
    }, true);
    // YouTube sometimes answers maxresdefault with a 120x90 grey placeholder image (HTTP 200/404 body) – swap to hqdefault
    elListGrid.addEventListener('load', function (e) {
      var img = e.target;
      if (img && img.tagName === 'IMG' && img.dataset.fb && img.naturalWidth && img.naturalWidth < 320) {
        var fb = img.dataset.fb; img.dataset.fb = ''; img.src = fb;
      }
    }, true);

    elListGrid.addEventListener('click', function (e) {
      var card = e.target.closest('.card'); if (!card) return;
      var w = findWork(card.getAttribute('data-uid'));
      if (w) openModal(w);
    });

    var searchTimer = null;
    elListSearch.addEventListener('input', function () {
      clearTimeout(searchTimer);
      searchTimer = setTimeout(applyListFilter, 120);
    });
    applyListFilter();
  }

  function esc(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  function findWork(uid) {
    for (var i = 0; i < WORKS.length; i++) if (WORKS[i].uid === uid) return WORKS[i];
    return null;
  }

  function applyListFilter() {
    var q = (elListSearch.value || '').trim().toLowerCase();
    var cards = elListGrid.querySelectorAll('.card');
    var shown = 0;
    Array.prototype.forEach.call(cards, function (c) {
      var okYear = listFilterYear === 'all' || c.getAttribute('data-year') === listFilterYear;
      var okQ = !q || c.getAttribute('data-q').indexOf(q) !== -1;
      var show = okYear && okQ;
      c.hidden = !show;
      if (show) shown++;
    });
    elListCount.textContent = shown + (shown === ALL_COUNT ? '' : ' / ' + ALL_COUNT);
    var empty = elListGrid.querySelector('.list-empty');
    if (!shown) {
      if (!empty) { empty = document.createElement('div'); empty.className = 'list-empty'; elListGrid.appendChild(empty); }
      empty.textContent = '검색 결과가 없습니다';
    } else if (empty) empty.remove();
  }

  function openList() {
    buildList();
    closeModal();
    toggleHelp(false);
    listOpen = true;
    elList.hidden = false;
    elList.scrollTop = 0;
    hideTooltip();
  }
  function closeList() { listOpen = false; elList.hidden = true; }

  /* ───────────────────────── 13. UI: MODAL ───────────────────────── */
  var elMImg = $('mImg'), elMNo = $('mNoThumb'), elMKicker = $('mKicker'), elMTitle = $('mTitle'), elMSub = $('mSub'), elMWatch = $('mWatch'), elMGo = $('mGo'), elMIndex = $('mIndex'), elMPrev = $('mPrev'), elMNext = $('mNext');

  function openModal(work) {
    modalWork = work; modalOpen = true;
    var list = BY_YEAR[work.year] || [];
    var pos = list.indexOf(work);
    var noStr = work.no < 10 ? '0' + work.no : String(work.no);
    elMKicker.textContent = 'MOTF ARCHIVE · ' + work.year + ' · NO. ' + noStr;
    elMTitle.textContent = work.displayName;
    elMIndex.textContent = (pos + 1) + ' / ' + list.length;

    if (work.youtubeId) {
      var hq = 'https://i.ytimg.com/vi/' + work.youtubeId + '/hqdefault.jpg';
      elMNo.hidden = true; elMImg.hidden = false;
      elMImg.alt = work.displayName;
      elMImg.onload = function () {
        if (elMImg.naturalWidth && elMImg.naturalWidth < 320 && elMImg.src.indexOf('hqdefault') === -1) { elMImg.src = hq; }
        else if (elMImg.naturalWidth && elMImg.naturalWidth < 320) { elMImg.hidden = true; elMNo.hidden = false; $('mNoYear').textContent = work.year; $('mNoName').textContent = work.displayName; }
      };
      elMImg.onerror = function () {
        if (elMImg.src.indexOf('hqdefault') === -1) { elMImg.src = hq; }
        else { elMImg.hidden = true; elMNo.hidden = false; $('mNoYear').textContent = work.year; $('mNoName').textContent = work.displayName; }
      };
      elMImg.src = 'https://i.ytimg.com/vi/' + work.youtubeId + '/maxresdefault.jpg';
      elMWatch.href = work.youtubeUrl;
      elMWatch.className = 'btn primary';
      elMWatch.innerHTML = 'YouTube에서 보기 <span aria-hidden="true">↗</span>';
      elMSub.textContent = [work.channel, work.videoTitle].filter(Boolean).join(' · ') || 'YouTube 영상 링크';
    } else {
      elMImg.hidden = true; elMImg.removeAttribute('src');
      elMNo.hidden = false;
      $('mNoYear').textContent = work.year;
      $('mNoName').textContent = work.displayName;
      elMWatch.href = work.searchUrl;
      elMWatch.className = 'btn primary srch';
      elMWatch.innerHTML = 'YouTube에서 검색 <span aria-hidden="true">↗</span>';
      elMSub.textContent = '유튜브 영상 링크가 확인되지 않은 작품입니다 — 검색 결과로 이동합니다';
    }
    elModal.hidden = false;
    hideTooltip();
  }

  function closeModal() {
    modalOpen = false; modalWork = null;
    elModal.hidden = true;
  }

  function stepModal(dir) {
    if (!modalWork) return;
    var list = BY_YEAR[modalWork.year] || [];
    var pos = list.indexOf(modalWork);
    if (pos < 0) return;
    var next = (pos + dir + list.length) % list.length;
    openModal(list[next]);
  }

  function goToWork(work) {
    var room = getRoom(String(work.year));
    var v = work._view;
    if (!v) { v = { x: room.spawn.x, z: room.spawn.z, yaw: room.spawn.yaw }; }
    closeModal(); closeList(); toggleHelp(false);
    goTo(String(work.year), { x: v.x, z: v.z, yaw: v.yaw, pitch: v.pitch || 0 });
  }

  /* ───────────────────────── 14. RENDER LOOP ───────────────────────── */
  var lastT = 0;
  function tick(now) {
    requestAnimationFrame(tick);
    var dt = Math.min(0.05, (now - lastT) / 1000 || 0.016);
    lastT = now;
    if (!renderer) return;
    updateMovement(dt);
    camera.rotation.y = yaw;
    camera.rotation.x = pitch;
    renderer.render(scene, camera);
  }

  /* ───────────────────────── 15. BOOT ───────────────────────── */
  var started = false;
  function boot() {
    if ('ontouchstart' in window || (window.matchMedia && window.matchMedia('(pointer: coarse)').matches)) {
      document.body.classList.add('touch');
    }
    buildSelect();
    bindInput();
    $('btnList').addEventListener('click', function () { if (listOpen) closeList(); else openList(); });
    $('listClose').addEventListener('click', closeList);
    $('btnHelp').addEventListener('click', function () { toggleHelp(); });
    $('helpClose').addEventListener('click', function () { toggleHelp(false); });
    $('mClose').addEventListener('click', closeModal);
    $('mGo').addEventListener('click', function () { if (modalWork) goToWork(modalWork); });
    $('mPrev').addEventListener('click', function () { stepModal(-1); });
    $('mNext').addEventListener('click', function () { stepModal(1); });
    elModal.addEventListener('click', function (e) { if (e.target && e.target.getAttribute && e.target.getAttribute('data-close') !== null) closeModal(); });
    $('brandHome').addEventListener('click', function (e) { e.preventDefault(); closeModal(); closeList(); toggleHelp(false); if (currentRoom && currentRoom.key === 'lobby') { /* already */ } else returnToLobby(currentRoom); });

    // wait for fonts (best-effort) so canvas textures render in Pretendard
    function start() {
      if (started) return; started = true;
      if (!initThree()) return;
      onResize();
      // build lobby & activate
      Object.keys(rooms).forEach(function (k) { rooms[k].group.visible = false; });
      activateRoom('lobby');
      requestAnimationFrame(tick);
      setTimeout(function () { elLoader.classList.add('done'); }, 350);
      setTimeout(function () { elHint.classList.add('off'); }, 9000);
    }
    if (document.fonts && document.fonts.load) {
      Promise.all([
        document.fonts.load('400 20px Pretendard', '가'),
        document.fonts.load('500 20px Pretendard', '가'),
        document.fonts.load('600 20px Pretendard', '가'),
        document.fonts.load('700 20px Pretendard', '가')
      ]).then(start).catch(start);
      setTimeout(function () { if (!renderer) start(); }, 1600);
    } else start();
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot);
  else boot();
})();
