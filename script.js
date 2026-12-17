"use strict";

/* 學號：網頁標題與畫面標題都由這裡產生 */
const STUDENT_ID = "1122962";
document.title = STUDENT_ID + " FinalTerm 九路圍棋";

/* 貼目：補償白方後下，固定 7.5 目（7 目補償 + 0.5 避免和棋） */
const KOMI = 7.5;

/* ============================================================
   1. 圍棋規則：0 空、1 黑、2 白；位置 p = y*9 + x
   ============================================================ */
const N = 9, NN = 81;
const NB = Array.from({length: NN}, (_, p) => {
  const x = p % N, y = (p / N) | 0, a = [];
  if (x > 0) a.push(p - 1); if (x < N - 1) a.push(p + 1);
  if (y > 0) a.push(p - N); if (y < N - 1) a.push(p + N);
  return a;
});
const keyOf = b => b.join("");

/* 找出整塊棋與它的氣 */
function groupOf(b, p) {
  const c = b[p], stones = [p], seen = new Set([p]), libs = new Set();
  for (let i = 0; i < stones.length; i++)
    for (const q of NB[stones[i]]) {
      if (b[q] === 0) libs.add(q);
      else if (b[q] === c && !seen.has(q)) { seen.add(q); stones.push(q); }
    }
  return {stones, libs};
}

/* 嘗試落子：處理提子、禁自殺、打劫（禁止全局同形再現） */
function tryMove(b, p, c, seen) {
  if (b[p]) return {ok: false, why: "這裡已經有棋子了"};
  const nb = b.slice(), cap = [];
  nb[p] = c;
  for (const q of NB[p]) if (nb[q] === 3 - c) {
    const g = groupOf(nb, q);
    if (!g.libs.size) for (const s of g.stones) { nb[s] = 0; cap.push(s); }
  }
  if (!groupOf(nb, p).libs.size) return {ok: false, why: "禁著點：下在這裡會沒有氣"};
  if (seen && seen.has(keyOf(nb))) return {ok: false, why: "打劫：不能立刻提回，請先下別處"};
  return {ok: true, b: nb, cap};
}

/* 數子法計分；dead 為死子集合 */
function scoreBoard(b, dead, komi) {
  const w = b.map((v, i) => dead.has(i) ? 0 : v), own = new Array(NN).fill(0), seen = new Set();
  const r = {stones: [0, 0, 0], terr: [0, 0, 0], own};
  for (let p = 0; p < NN; p++) {
    if (w[p]) { r.stones[w[p]]++; continue; }
    if (seen.has(p)) continue;
    const area = [p]; let touch = 0; seen.add(p);
    for (let i = 0; i < area.length; i++) for (const q of NB[area[i]]) {
      if (w[q]) touch |= w[q]; else if (!seen.has(q)) { seen.add(q); area.push(q); }
    }
    if (touch === 1 || touch === 2) { r.terr[touch] += area.length; for (const q of area) own[q] = touch; }
  }
  r.black = r.stones[1] + r.terr[1];
  r.white = r.stones[2] + r.terr[2] + komi;
  return r;
}

/* ============================================================
   2. 電腦對手：蒙地卡羅樹搜尋（MCTS + RAVE），純 JavaScript
   ============================================================ */
const W = 11, SZ = 121, DIR = [1, -1, W, -W], DIA = [W + 1, W - 1, -W + 1, -W - 1];
const toPad = p => ((p / N | 0) + 1) * W + p % N + 1;
const toIdx = q => ((q / W | 0) - 1) * N + q % W - 1;
const PTS = Array.from({length: NN}, (_, p) => toPad(p));

class Sim {
  constructor() {
    this.b = new Uint8Array(SZ).fill(3); this.ko = 0;
    this.em = new Uint8Array(NN); this.at = new Uint8Array(SZ); this.ne = 0;
    this.mark = new Int32Array(SZ); this.st = 0; this.stack = new Uint8Array(SZ); this.gn = 0; this.lib = 0;
  }
  load(b) { for (let p = 0; p < NN; p++) this.b[PTS[p]] = b[p]; this.ko = 0; this.index(); }
  copy(o) { this.b.set(o.b); this.ko = o.ko; this.em.set(o.em); this.at.set(o.at); this.ne = o.ne; }
  index() { this.ne = 0; for (const q of PTS) if (!this.b[q]) this.add(q); }
  add(q) { this.at[q] = this.ne; this.em[this.ne++] = q; }
  del(q) { const i = this.at[q], l = this.em[--this.ne]; this.em[i] = l; this.at[l] = i; }
  /* 計算氣數，達 max 即停 */
  libs(p, max) {
    const b = this.b, c = b[p], s = this.stack, m = this.mark, t = ++this.st;
    let n = 1, L = 0; s[0] = p; m[p] = t;
    for (let i = 0; i < n; i++) for (let d = 0; d < 4; d++) {
      const q = s[i] + DIR[d]; if (m[q] === t) continue;
      const v = b[q];
      if (v === 0) { m[q] = t; this.lib = q; if (++L >= max) return L; }
      else if (v === c) { m[q] = t; s[n++] = q; }
    }
    this.gn = n; return L;
  }
  play(p, c) {
    const b = this.b; if (b[p] || p === this.ko) return false;
    b[p] = c; let cap = 0, cp = 0, free = false;
    for (let d = 0; d < 4; d++) {
      const q = p + DIR[d];
      if (b[q] === 0) free = true;
      else if (b[q] === 3 - c && this.libs(q, 1) === 0) {
        for (let i = 0; i < this.gn; i++) { const s = this.stack[i]; b[s] = 0; this.add(s); cp = s; }
        cap += this.gn;
      }
    }
    if (!cap && !free && this.libs(p, 1) === 0) { b[p] = 0; return false; }
    this.del(p); this.ko = 0;
    if (cap === 1 && this.libs(p, 2) === 1 && this.gn === 1) this.ko = cp;
    return true;
  }
  eye(p, c) {
    const b = this.b;
    for (let d = 0; d < 4; d++) { const v = b[p + DIR[d]]; if (v !== c && v !== 3) return false; }
    let bad = 0, edge = 0;
    for (let d = 0; d < 4; d++) { const v = b[p + DIA[d]]; if (v === 3) edge = 1; else if (v === 3 - c) bad++; }
    return bad + edge < 2;
  }
  /* 隨機模擬到終局；優先吃子與逃子 */
  playout(c, last, passes, amaf) {
    for (let k = 0; k < 220 && passes < 2; k++) {
      let mv = 0;
      if (last && Math.random() < .85) {
        if (this.b[last] === 3 - c && this.libs(last, 2) === 1) { const l = this.lib; if (this.play(l, c)) mv = l; }
        for (let d = 0; d < 4 && !mv; d++) {
          const q = last + DIR[d];
          if (this.b[q] === c && this.libs(q, 2) === 1) {
            const l = this.lib; let f = 0;
            for (let e = 0; e < 4; e++) if (this.b[l + DIR[e]] === 0) f++;
            if (f >= 2 && this.play(l, c)) mv = l;
          }
        }
      }
      if (!mv && this.ne) {
        const n = this.ne, s = Math.random() * n | 0;
        for (let i = 0; i < n; i++) {
          const p = this.em[(s + i) % n];
          if (!this.eye(p, c) && this.play(p, c)) { mv = p; break; }
        }
      }
      if (mv) { passes = 0; if (amaf && !amaf[mv]) amaf[mv] = c; } else { passes++; this.ko = 0; }
      last = mv; c = 3 - c;
    }
  }
  /* 累計歸屬並回傳黑方領先數（未含貼目） */
  result(own) {
    let d = 0;
    for (let i = 0; i < NN; i++) {
      const p = PTS[i]; let v = this.b[p];
      if (!v) { let t = 0; for (let k = 0; k < 4; k++) { const q = this.b[p + DIR[k]]; if (q < 3) t |= q; } v = t === 3 ? 0 : t; }
      const s = v === 1 ? 1 : v === 2 ? -1 : 0; d += s; if (own) own[i] += s;
    }
    return d;
  }
}

class Mcts {
  constructor(b, color, komi, allowed, last) {
    this.root = new Sim(); this.root.load(b); this.sim = new Sim();
    this.color = color; this.komi = komi; this.own = new Float64Array(NN); this.n = 0;
    this.amaf = new Uint8Array(SZ);
    this.node = {m: last == null ? 0 : toPad(last), n: 0, w: 0, kids: null};
    this.sim.copy(this.root); this.expand(this.node, color);
    const ok = new Set(allowed.map(toPad));
    this.node.kids = this.node.kids.filter(k => ok.has(k.m));
  }
  expand(node, c) {
    const s = this.sim, b = s.b, kids = [], last = node.m;
    for (let i = 0; i < s.ne; i++) {
      const p = s.em[i]; if (p === s.ko || s.eye(p, c)) continue;
      const x = p % W - 1, y = (p / W | 0) - 1, e = Math.min(x, y, 8 - x, 8 - y);
      let v = .5, free = 0, near = 0, mate = 0;
      for (let d = 0; d < 4; d++) {
        const q = p + DIR[d], o = b[q];
        if (o === 0) free++;
        else if (o === 3 - c) { near++; if (s.libs(q, 2) === 1) v += .3; }
        else if (o === c) { near++; mate++; if (s.libs(q, 2) === 1) v += .12; }
      }
      if (e === 0) v -= near ? .06 : .25; else if (e === 1) v -= near ? 0 : .1; else v += .05;
      if (free <= 1 && !mate) v -= .15;
      if (last) { const dx = Math.abs(p % W - last % W), dy = Math.abs((p / W | 0) - (last / W | 0)); if (dx + dy <= 2) v += .08; }
      v = Math.max(.05, Math.min(.95, v));
      kids.push({m: p, n: 0, w: 0, rn: 10, rw: 10 * v, kids: null});
    }
    node.kids = kids;
  }
  step() {
    const s = this.sim; s.copy(this.root); this.amaf.fill(0);
    let node = this.node, c = this.color, passes = 0; const path = [node];
    while (node.kids && passes < 2) {
      let best = null, bv = -1; const lg = Math.sqrt(Math.log(node.n + 2));
      for (const k of node.kids) {
        const be = Math.sqrt(400 / (3 * k.n + 400));
        const v = (k.n ? k.w / k.n * (1 - be) + k.rw / k.rn * be : k.rw / k.rn) + .14 * lg / Math.sqrt(k.n + 1);
        if (v > bv) { bv = v; best = k; }
      }
      if (!best) { best = {m: 0, n: 0, w: 0, rn: 1, rw: .5, kids: null}; node.kids.push(best); }
      if (best.m) {
        if (!s.play(best.m, c)) { node.kids.splice(node.kids.indexOf(best), 1); continue; }
        passes = 0;
      } else { passes++; s.ko = 0; }
      node = best; path.push(node); c = 3 - c;
    }
    if (!node.kids && node.n >= 3 && passes < 2) this.expand(node, c);
    s.playout(c, node.m, passes, this.amaf);
    const win = s.result(this.own) - this.komi > 0 ? 1 : 2;
    for (let i = path.length - 1; i >= 0; i--) {
      const nd = path[i], tc = i % 2 ? 3 - this.color : this.color; /* 此節點輪到誰下 */
      if (path[i + 1] && path[i + 1].m) this.amaf[path[i + 1].m] = tc;
      nd.n++; if (win !== tc) nd.w++;
      if (nd.kids) for (const k of nd.kids) if (this.amaf[k.m] === tc) { k.rn++; if (win === tc) k.rw++; }
    }
    this.n++;
  }
  best() {
    let b = null; for (const k of this.node.kids) if (!b || k.n > b.n) b = k;
    return b && b.m ? {p: toIdx(b.m), wr: b.n ? b.w / b.n : .5} : null;
  }
}

/* 以大量模擬估計每一點的歸屬（-1 白 … +1 黑） */
function ownership(b, turn, n = 400) {
  const r = new Sim(), s = new Sim(), own = new Array(NN).fill(0); r.load(b);
  for (let i = 0; i < n; i++) { s.copy(r); s.playout(i % 2 ? turn : 3 - turn, 0, 0, null); s.result(own); }
  return own.map(v => v / n);
}
function guessDead(b, own) {
  const dead = new Set(), seen = new Set();
  for (let p = 0; p < NN; p++) if (b[p] && !seen.has(p)) {
    const g = groupOf(b, p).stones; let v = 0;
    for (const q of g) { seen.add(q); v += own[q]; }
    if (v / g.length * (b[p] === 1 ? 1 : -1) < -.4) g.forEach(q => dead.add(q));
  }
  return dead;
}

/* ============================================================
   3. 聲音：全部由 Web Audio 即時合成，不需任何音檔
   ============================================================ */
const Sound = {
  ctx: null, notes: {}, timer: 0, next: 0, beat: 0, deg: 5, motif: [],
  init() {
    if (this.ctx) { this.ctx.resume(); return; }
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
    const a = this.ctx = new AC();
    this.out = a.createDynamicsCompressor(); this.out.connect(a.destination);
    this.music = a.createGain(); this.sfx = a.createGain();
    /* 殘響 */
    const len = a.sampleRate * 2.6, ir = a.createBuffer(2, len, a.sampleRate);
    for (let ch = 0; ch < 2; ch++) { const d = ir.getChannelData(ch); for (let i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / len, 3.2); }
    const rv = a.createConvolver(), wet = a.createGain(); rv.buffer = ir; wet.gain.value = .35;
    this.music.connect(this.out); this.music.connect(rv); rv.connect(wet); wet.connect(this.out);
    this.sfx.connect(this.out);
    /* 竹林風聲：濾波噪音，強弱緩慢起伏 */
    const wl = a.sampleRate * 4, wb = a.createBuffer(1, wl, a.sampleRate), wd = wb.getChannelData(0); for (let i = 0; i < wl; i++) wd[i] = Math.random() * 2 - 1;
    const ws = a.createBufferSource(), wf = a.createBiquadFilter(), wg = a.createGain(), lfo = a.createOscillator(), lg = a.createGain();
    ws.buffer = wb; ws.loop = true; wf.type = "bandpass"; wf.frequency.value = 900; wf.Q.value = .5; wg.gain.value = .035; lfo.frequency.value = .09; lg.gain.value = .025;
    lfo.connect(lg); lg.connect(wg.gain); ws.connect(wf); wf.connect(wg); wg.connect(this.music); ws.start(); lfo.start();
    this.volumes(); this.next = a.currentTime + .3;
    this.timer = setInterval(() => this.schedule(), 120);
  },
  volumes() {
    if (!this.ctx) return; const t = this.ctx.currentTime;
    this.music.gain.setTargetAtTime((+$("vMusic").value / 100) ** 2 * .9, t, .05);
    this.sfx.gain.setTargetAtTime((+$("vSfx").value / 100) ** 2 * 1.2, t, .05);
  },
  /* Karplus–Strong 撥弦，模擬古箏 */
  string(midi) {
    if (this.notes[midi]) return this.notes[midi];
    const sr = this.ctx.sampleRate, f = 440 * 2 ** ((midi - 69) / 12), P = Math.round(sr / f), L = sr * 3 | 0;
    const buf = this.ctx.createBuffer(1, L, sr), d = buf.getChannelData(0);
    let pr = 0; for (let i = 0; i < P; i++) { pr = pr * .45 + (Math.random() * 2 - 1) * .55; d[i] = pr; }
    const k = Math.pow(.001, 1 / (f * 2.8));
    for (let i = P; i < L; i++) d[i] = k * .5 * (d[i - P] + d[i - P + (i > P ? -1 : 0)]);
    for (let i = L - 4000; i < L; i++) d[i] *= (L - i) / 4000;
    return this.notes[midi] = buf;
  },
  pluck(midi, t, g, bend) {
    const s = this.ctx.createBufferSource(), v = this.ctx.createGain(), p = this.ctx.createStereoPanner ? this.ctx.createStereoPanner() : null;
    s.buffer = this.string(midi); v.gain.value = g;
    if (bend) { s.playbackRate.setValueAtTime(.944, t + .02); s.playbackRate.linearRampToValueAtTime(1, t + .16); }
    s.connect(v); if (p) { p.pan.value = (midi - 67) / 40; v.connect(p); p.connect(this.music); } else v.connect(this.music);
    s.start(t);
  },
  /* 五聲音階的生成式配樂；音區與速度隨一日時段改變 */
  schedule() {
    const a = this.ctx; if (a.state !== "running") return;
    if (this.next < a.currentTime - .5) this.next = a.currentTime + .1;
    const ph = Math.min(3, day * 3 + .3 | 0), step = [.46, .4, .48, .58][ph], base = [62, 62, 60, 57][ph];
    const sc = [0, 2, 4, 7, 9], hz = d => base + 12 * Math.floor(d / 5) + sc[((d % 5) + 5) % 5];
    while (this.next < a.currentTime + .5) {
      const t = this.next + Math.random() * .015, b = this.beat % 16, bar = this.beat / 16 | 0;
      if (b === 0 || b === 8) {
        const r = [0, 3, 4, 3][bar % 4] - (b ? 2 : 0);
        this.pluck(hz(r) - 12, t, .34); this.pluck(hz(r + 3) - 12, t + step * 1.0, .16);
      }
      let d = null; const rep = bar % 4 === 2;                       /* 每四小節再現一次動機 */
      if (rep && this.motif[b] !== undefined) d = this.motif[b];
      else if (Math.random() < [.95, .2, .6, .35, .75, .2, .6, .3][b % 8] && b < 14) {
        this.deg += [-2, -1, -1, 1, 1, 2][Math.random() * 6 | 0];
        if (this.deg < 2) this.deg = 4; if (this.deg > 10) this.deg = 8; d = this.deg;
      }
      if (bar % 4 === 0) this.motif[b] = d;
      if (d !== null && d !== undefined) this.pluck(hz(d), t, .3 + Math.random() * .12, Math.random() < .18);
      if (b === 14 && bar % 4 === 3) for (let i = 0; i < 7; i++) this.pluck(hz(9 - i), t + i * .075, .13);  /* 刮奏 */
      this.next += step; this.beat++;
    }
  },
  tone(f, t, dur, g, type = "sine", f2) {
    const o = this.ctx.createOscillator(), v = this.ctx.createGain(); o.type = type;
    o.frequency.setValueAtTime(f, t); if (f2) o.frequency.exponentialRampToValueAtTime(f2, t + dur);
    v.gain.setValueAtTime(0, t); v.gain.linearRampToValueAtTime(g, t + .002); v.gain.exponentialRampToValueAtTime(.0001, t + dur);
    o.connect(v); v.connect(this.sfx); o.start(t); o.stop(t + dur + .02);
  },
  click(t, f, g) {
    const a = this.ctx, n = a.sampleRate * .03 | 0, bf = a.createBuffer(1, n, a.sampleRate), d = bf.getChannelData(0);
    for (let i = 0; i < n; i++) d[i] = (Math.random() * 2 - 1) * (1 - i / n) ** 4;
    const s = a.createBufferSource(), q = a.createBiquadFilter(), v = a.createGain();
    s.buffer = bf; q.type = "bandpass"; q.frequency.value = f; q.Q.value = 1.2; v.gain.value = g;
    s.connect(q); q.connect(v); v.connect(this.sfx); s.start(t);
  },
  play(name, x = 0) {
    if (!this.ctx) return; const t = this.ctx.currentTime + .001;
    if (name === "stone") {                                         /* 棋子敲擊木盤 */
      const c = x === 1 ? 1 : 1.18, r = 1 + (Math.random() - .5) * .08;
      this.click(t, 2600 * c * r, 1.6); this.tone(1150 * c * r, t, .05, .35, "triangle", 800); this.tone(210 * r, t, .13, .6, "sine", 120);
    } else if (name === "tick") { this.click(t, 3800 + Math.random() * 900, .8); this.tone(2300 + Math.random() * 400, t, .05, .14, "triangle"); }
    else if (name === "atari") { this.tone(880, t, .12, .12, "triangle"); this.tone(1174, t + .09, .18, .12, "triangle"); }
    else if (name === "bad") { this.tone(150, t, .12, .5, "triangle", 90); this.tone(130, t + .12, .14, .5, "triangle", 80); }
    else if (name === "pass") { [523, 1046 * 1.01, 1568 * 1.02].forEach((f, i) => this.tone(f, t, 1.4 - i * .35, .22 / (i + 1))); }
    else if (name === "undo") this.tone(520, t, .16, .2, "triangle", 260);
    else if (name === "win") [0, 2, 4, 7, 9, 12].forEach((s, i) => this.tone(392 * 2 ** (s / 12), t + i * .12, .9, .24, "triangle"));
    else if (name === "lose") [9, 7, 4, 2, 0].forEach((s, i) => this.tone(294 * 2 ** (s / 12), t + i * .2, .9, .22, "triangle"));
  }
};

/* ============================================================
   4. 棋盤繪製與動畫
   ============================================================ */
const $ = id => document.getElementById(id);
const cv = $("board"), g = cv.getContext("2d"), fxc = $("fx"), fx = fxc.getContext("2d");
const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
let S = 0, dpr = 1, CELL = 0, MG = 0, R = 0, wood, spr = [], leaf, day = 0;
const px = p => MG + (p % N) * CELL, py = p => MG + (p / N | 0) * CELL;
const mk = (w, h) => { const c = document.createElement("canvas"); c.width = w; c.height = h; return c; };
const rnd = (a, b) => a + Math.random() * (b - a);

function resize() {
  dpr = Math.min(2, devicePixelRatio || 1);
  fxc.width = innerWidth * dpr; fxc.height = innerHeight * dpr;
  const s = cv.clientWidth * dpr | 0; if (s && s !== S) bake(s);
}
/* 預先繪製木紋、棋子與竹影 */
function bake(s, bold = 1) {
  S = cv.width = cv.height = s; MG = S * .1; CELL = S * .1; R = CELL * .47;
  /* 榧木紋 */
  wood = mk(S, S); let c = wood.getContext("2d");
  const gr = c.createLinearGradient(0, 0, S, 0);
  ["#dfb05f", "#e9c078", "#e0b264", "#edc781", "#deae5c"].forEach((k, i) => gr.addColorStop(i / 4, k));
  c.fillStyle = gr; c.fillRect(0, 0, S, S);
  for (let i = 0, x = 0; x < S * 1.05; i++) {
    x += S * rnd(.005, .019); const a = rnd(0, 6), w = S * rnd(.001, .006);
    c.strokeStyle = `rgba(146,92,30,${rnd(.08, .24)})`; c.lineWidth = rnd(.5, 1.6) * dpr; c.beginPath();
    for (let y = 0; y <= S; y += S / 24) c.lineTo(x + Math.sin(y / S * 3 + a) * w + Math.sin(y / S * 9 + a) * w * .3, y);
    c.stroke();
  }
  c.strokeStyle = "#3a260f"; c.lineCap = "square";
  for (let i = 0; i < N; i++) {
    c.lineWidth = (i % 8 ? 1 : 2) * Math.max(1, S / 800) * bold;
    c.beginPath(); c.moveTo(MG + i * CELL, MG); c.lineTo(MG + i * CELL, MG + 8 * CELL); c.moveTo(MG, MG + i * CELL); c.lineTo(MG + 8 * CELL, MG + i * CELL); c.stroke();
  }
  c.fillStyle = "#3a260f";
  for (const p of [20, 24, 40, 56, 60]) { c.beginPath(); c.arc(px(p), py(p), S * .006 * Math.sqrt(bold), 0, 7); c.fill(); }
  c.font = `${S * (bold > 1 ? .03 : .022)}px "LXGW WenKai TC",sans-serif`; c.textAlign = "center"; c.textBaseline = "middle"; c.fillStyle = "rgba(58,38,15,.8)";
  for (let i = 0; i < N; i++) { c.fillText("ABCDEFGHJ"[i], MG + i * CELL, S - MG * .27); c.fillText(9 - i, MG * .27, MG + i * CELL); }
  /* 棋子：黑石霧面、白石溫潤，以邊緣暗部、棋盤反光與高光做出厚度 */
  const D = Math.ceil(R * 2 + 4);
  spr = [null, 0, 1].map(v => {
    if (v === null) return null;
    const k = mk(D, D), q = k.getContext("2d"), m = D / 2, full = f => { q.fillStyle = f; q.fillRect(0, 0, D, D); };
    const rad = (x, y, r0, r1, stops) => { const f = q.createRadialGradient(m + R * x, m + R * y, R * r0, m + R * x, m + R * y, R * r1); stops.forEach(([t, c]) => f.addColorStop(t, c)); return f; };
    q.beginPath(); q.arc(m, m, R, 0, 7); q.clip();
    if (v === 0) {
      full(rad(-.3, -.35, 0, 1.45, [[0, "#5b6066"], [.4, "#303337"], [.8, "#17181a"], [1, "#0c0d0e"]]));
      full(rad(-.36, -.42, 0, .5, [[0, "rgba(255,255,255,.34)"], [.5, "rgba(255,255,255,.09)"], [1, "rgba(255,255,255,0)"]]));
      full(rad(.1, .12, .72, 1.12, [[0, "rgba(190,205,220,0)"], [.75, "rgba(190,205,220,.12)"], [1, "rgba(190,205,220,0)"]]));
    } else {
      full(rad(-.28, -.34, 0, 1.6, [[0, "#ffffff"], [.4, "#fdfcf8"], [.72, "#f1ede2"], [1, "#d3ccbb"]]));
      full(rad(-.12, -.14, .7, 1.2, [[0, "rgba(120,100,66,0)"], [.6, "rgba(120,100,66,.16)"], [1, "rgba(96,78,48,.42)"]]));   /* 邊緣厚度 */
      full(rad(.42, .5, 0, .5, [[0, "rgba(255,236,196,.4)"], [1, "rgba(255,236,196,0)"]]));                                     /* 棋盤反光 */
      full(rad(.16, .2, .25, 1.1, [[0, "rgba(150,132,98,0)"], [.8, "rgba(150,132,98,.13)"], [1, "rgba(150,132,98,0)"]]));
      full(rad(-.36, -.42, 0, .34, [[0, "rgba(255,255,255,1)"], [.5, "rgba(255,255,255,.85)"], [1, "rgba(255,255,255,0)"]])); /* 高光 */
    }
    return k;
  });
  /* 竹葉影（以 shadowBlur 產生柔邊） */
  leaf = mk(S, S); c = leaf.getContext("2d"); c.shadowColor = "rgba(40,30,10,.9)"; c.shadowBlur = S * .018; c.shadowOffsetX = S * 3;
  for (let i = 0; i < 26; i++) {
    const bx = S * rnd(.0, .75), by = S * rnd(0, .42) * (1 - bx / S * .7);
    c.save(); c.translate(bx - S * 3, by); c.rotate(rnd(.2, 1.5)); c.beginPath(); c.moveTo(0, 0);
    const l = S * rnd(.12, .24), w = l * .085; c.quadraticCurveTo(l * .35, -w * 2, l, 0); c.quadraticCurveTo(l * .35, w * 2, 0, 0); c.fill(); c.restore();
  }
}

/* 一日光線：清晨 → 正午 → 黃昏 → 夜 */
const SKY = [
  {bg: [74, 102, 112], tint: [226, 234, 244], s: [.34, .13], leaf: .16},
  {bg: [58, 100, 76], tint: [255, 255, 250], s: [.05, .13], leaf: .22},
  {bg: [128, 64, 46], tint: [255, 205, 160], s: [-.38, .15], leaf: .2},
  {bg: [27, 35, 64], tint: [200, 206, 230], s: [.14, .18], leaf: .1}];
const NAMES = ["清晨", "正午", "黃昏", "入夜"];
let sky = SKY[0], lastBg = "";
function light() {
  const f = Math.min(2.999, day * 3), i = f | 0, k = f - i, a = SKY[i], b = SKY[i + 1], m = (u, v) => u + (v - u) * k;
  sky = {bg: a.bg.map((v, j) => m(v, b.bg[j]) | 0), tint: a.tint.map((v, j) => m(v, b.tint[j]) | 0), s: a.s.map((v, j) => m(v, b.s[j])), leaf: m(a.leaf, b.leaf)};
  const s = `rgb(${sky.bg})`; if (s === lastBg) return; lastBg = s;
  const r = document.documentElement.style;
  r.setProperty("--bg", s); r.setProperty("--sx", sky.s[0] * 45 + "px"); r.setProperty("--sy", sky.s[1] * 60 + "px");
}

let drops = new Map(), ghosts = [], rings = [], flies = [], parts = [], hover = -1, kb = false, bump = 0, est = null, terrT = 0, nudge = null;

function drawStone(p, c, now) {
  let z = 0, sc = 1, al = 1, ox = 0, oy = 0; const d = drops.get(p);
  if (d) {
    const t = (now - d) / DROP;
    if (t < 0) return;
    if (t < 1) { z = 1 - t * t * t; al = Math.min(1, t * 4); }
    else if (t < 2.2) { const u = (t - 1) / 1.2; z = Math.sin(u * Math.PI) * .07 * (1 - u); }  /* 輕微回彈 */
    else drops.delete(p);
    sc = 1 + z * .75;
  }
  if (nudge && nudge.p !== p) {                                        /* 落子震動鄰近棋子 */
    const u = (now - nudge.t) / 260;
    if (u >= 0 && u < 1) {
      const dx = px(p) - px(nudge.p), dy = py(p) - py(nudge.p), q = Math.hypot(dx, dy);
      if (q < CELL * 2.3) { const k = Math.sin(u * Math.PI * 3) * (1 - u) * CELL * .05 * CELL / q; ox = dx / q * k; oy = dy / q * k; }
    }
  }
  const x = px(p) + ox, y = py(p) + oy, dead = G.dead.has(p) && G.phase !== "play" && viewing() === null;
  const L = Math.hypot(...sky.s), an = Math.atan2(sky.s[1], sky.s[0]), far = (1 + z * 5) * CELL;
  g.save(); g.globalAlpha = (dead ? .15 : .42) * al * (1 - z * .45); g.translate(x + sky.s[0] * far * .6, y + sky.s[1] * far * .6); g.rotate(an); g.scale(1 + L * .7, 1);
  const rr = R * (1.08 + z * .5), sg = g.createRadialGradient(0, 0, rr * .55, 0, 0, rr); sg.addColorStop(0, "#1c1204"); sg.addColorStop(1, "rgba(28,18,4,0)");
  g.fillStyle = sg; g.beginPath(); g.arc(0, 0, rr, 0, 7); g.fill(); g.restore();
  const im = spr[c], w = im.width * sc;
  g.globalAlpha = dead ? .42 : al; g.drawImage(im, x - w / 2, y - w / 2 - z * CELL * .5, w, w); g.globalAlpha = 1;
}

const DROP = calm ? 1 : 230;
function frame(now) {
  requestAnimationFrame(frame); if (!S) return;
  const st = shown(), target = G.phase === "menu" ? 0 : Math.min(1, movesAt(viewing() ?? G.hist.length - 1) / 54);
  day += (target - day) * .025; light();
  stepView(now);
  if (is3d()) { draw3d(now); if (V3.mix < .5) { drawFx(now); return; } }
  g.setTransform(1, 0, 0, 1, 0, 0); g.drawImage(wood, 0, 0);
  /* 竹影與大部分光色只落在棋盤上，棋子保持乾淨 */
  g.save(); g.globalAlpha = sky.leaf; const sw = calm ? 0 : Math.sin(now / 2600) * .022 + Math.sin(now / 1100) * .006; g.rotate(sw); g.drawImage(leaf, sky.s[0] * S * .12, 0); g.restore();
  const tint = k => { g.save(); g.setTransform(1, 0, 0, 1, 0, 0); g.globalCompositeOperation = "multiply"; g.fillStyle = `rgb(${sky.tint.map(v => 255 * (v / 255) ** k | 0)})`; g.fillRect(0, 0, S, S); g.restore(); };
  tint(.7);
  if (bump > now) { const k = (bump - now) / 160; g.translate(0, Math.sin(k * 14) * k * S * .0025); }

  /* 地盤：由中心向外擴散顯示 */
  if ((G.phase === "score" || G.phase === "over") && G.score && viewing() === null) {
    for (let p = 0; p < NN; p++) if (G.score.own[p]) {
      const dl = (Math.hypot(p % N - 4, (p / N | 0) - 4)) * 90, k = calm ? 1 : Math.max(0, Math.min(1, (now - terrT - dl) / 260)); if (!k) continue;
      const s = CELL * .3 * k * (1 + .35 * Math.sin(k * Math.PI));
      if (G.dead.has(p)) continue;
      mark(p, G.score.own[p], s);
    }
  }
  for (let p = 0; p < NN; p++) if (st.b[p] && !drops.has(p)) drawStone(p, st.b[p], now);
  ghosts = ghosts.filter(h => h.t > now); for (const h of ghosts) drawStone(h.p, h.c, now);
  for (const p of [...drops.keys()]) if (st.b[p]) drawStone(p, st.b[p], now); else drops.delete(p);
  if (G.score && G.phase !== "play" && viewing() === null) for (const p of G.dead) mark(p, 3 - st.b[p], CELL * .3);

  /* 叫吃：只剩一口氣時脈動 */
  if ($("oAtari").checked && G.phase === "play") {
    const k = calm ? .5 : (Math.sin(now / 260) + 1) / 2; g.lineWidth = CELL * .05; g.strokeStyle = `rgba(214,58,36,${.45 + k * .5})`;
    for (const p of G.atari) if (!drops.has(p)) { g.beginPath(); g.arc(px(p), py(p), R * (.86 + k * .08), 0, 7); g.stroke(); }
  }
  /* 最後一手／手順 */
  if ($("oNum").checked) {
    g.font = `700 ${CELL * .36}px sans-serif`; g.textAlign = "center"; g.textBaseline = "middle";
    const end = viewing() ?? G.hist.length - 1, num = {}; let k = 0;
    for (let i = 1; i <= end; i++) { k++; if (G.hist[i].m !== null) num[G.hist[i].m] = k; }
    for (const p in num) if (st.b[p] && !drops.has(+p)) { g.fillStyle = +p === st.m ? "#e0452b" : st.b[p] === 1 ? "#fff" : "#222"; g.fillText(num[p], px(+p), py(+p) + CELL * .02); }
  } else if (st.m !== null && st.b[st.m] && !drops.has(st.m)) {
    g.fillStyle = st.b[st.m] === 1 ? "#f2c14e" : "#c8371f"; g.beginPath(); g.arc(px(st.m), py(st.m), R * .22, 0, 7); g.fill();
  }
  /* 落子預覽 */
  if (hover >= 0 && canPlay() && !st.b[hover]) { g.globalAlpha = .45; const im = spr[st.turn === 1 ? 1 : 2]; g.drawImage(im, px(hover) - im.width / 2, py(hover) - im.height / 2); g.globalAlpha = 1; }
  if (kb && hover >= 0) { g.strokeStyle = "#b3331c"; g.lineWidth = CELL * .05; g.strokeRect(px(hover) - R, py(hover) - R, R * 2, R * 2); }
  /* 形勢 */
  if (est) {
    const k = Math.min(1, (now - est.t) / 300, (est.t + 5000 - now) / 400); if (k <= 0 && now > est.t + 300) est = null;
    else if (k > 0) for (let p = 0; p < NN; p++) { const v = est.o[p]; if (Math.abs(v) > .25) mark(p, v > 0 ? 1 : 2, CELL * .42 * Math.abs(v) * k); }
  }
  /* 漣漪 */
  rings = rings.filter(r => now - r.t < r.d);
  for (const r of rings) {                                             /* 柔邊光圈：亮緣向外擴散並淡出 */
    const u = (now - r.t) / r.d; if (u < 0) continue; const x = px(r.p), y = py(r.p), o = R + CELL * r.s * (1 - (1 - u) ** 3), w = CELL * .3, a = (1 - u) ** 1.5 * .7;
    const f = g.createRadialGradient(x, y, Math.max(0, o - w), x, y, o + w * .5); f.addColorStop(0, `rgba(${r.c},0)`); f.addColorStop(.66, `rgba(${r.c},${a})`); f.addColorStop(1, `rgba(${r.c},0)`);
    g.fillStyle = f; g.beginPath(); g.arc(x, y, o + w * .5, 0, 7); g.arc(x, y, R * .97, 7, 0, true); g.fill();
  }
  drawNigiri2(now);
  tint(.3);
  drawFx(now);
}
function mark(p, c, s) { g.fillStyle = c === 1 ? "#17181a" : "#fffdf5"; g.strokeStyle = c === 1 ? "rgba(255,255,255,.55)" : "rgba(60,40,10,.6)"; g.lineWidth = Math.max(1, S / 900); g.fillRect(px(p) - s / 2, py(p) - s / 2, s, s); g.strokeRect(px(p) - s / 2, py(p) - s / 2, s, s); }

/* 全畫面特效：提子飛行、木屑、螢火蟲、花瓣 */
let flyDirty = false;
function drawFx(now) {
  if (!calm && !is3d() && day > .8 && parts.filter(p => p.k === "fire").length < 14 && Math.random() < .04)
    parts.push({k: "fire", x: rnd(0, innerWidth), y: rnd(innerHeight * .2, innerHeight), vx: 0, vy: 0, t: now, d: rnd(4000, 9000), s: rnd(1.5, 3), a: rnd(0, 6)});
  if (!flies.length && !parts.length) { if (flyDirty) { fx.clearRect(0, 0, fxc.width, fxc.height); flyDirty = false; } return; }
  flyDirty = true; fx.setTransform(dpr, 0, 0, dpr, 0, 0); fx.clearRect(0, 0, innerWidth, innerHeight);
  for (const p of parts) {
    const u = (now - p.t) / p.d; if (u < 0) continue;
    if (p.k === "dust") { p.x += p.vx; p.y += p.vy; p.vx *= .93; p.vy *= .93; fx.fillStyle = `rgba(255,232,180,${(1 - u) * .8})`; fx.beginPath(); fx.arc(p.x, p.y, p.s, 0, 7); fx.fill(); }
    else if (p.k === "fire") { p.a += rnd(-.12, .12); p.x += Math.cos(p.a) * .5; p.y += Math.sin(p.a) * .4; const k = Math.sin(u * Math.PI) * (.55 + .45 * Math.sin(now / 300 + p.d)); fx.fillStyle = `rgba(214,240,130,${k * .25})`; fx.beginPath(); fx.arc(p.x, p.y, p.s * 3.5, 0, 7); fx.fill(); fx.fillStyle = `rgba(240,255,190,${k})`; fx.beginPath(); fx.arc(p.x, p.y, p.s, 0, 7); fx.fill(); }
    else { p.x += p.vx + Math.sin(now / 500 + p.a) * .7; p.y += p.vy; fx.save(); fx.translate(p.x, p.y); fx.rotate(now / 700 + p.a); fx.scale(1, Math.abs(Math.sin(now / 400 + p.a)) * .8 + .2); fx.fillStyle = p.c; fx.globalAlpha = Math.min(1, (1 - u) * 4); fx.beginPath(); fx.ellipse(0, 0, p.s, p.s * .6, 0, 0, 7); fx.fill(); fx.restore(); }
  }
  parts = parts.filter(p => now - p.t < p.d);
  for (const f of flies) {
    const u = (now - f.t) / 520; if (u < 0 || is3d()) continue; const e = u * u * (3 - 2 * u), q = f.r * (1 - e * .45) * (1 + Math.sin(u * Math.PI) * .5);
    fx.drawImage(spr[f.c === 1 ? 1 : 2], f.x + (f.tx - f.x) * e - q, f.y + (f.ty - f.y) * e - Math.sin(u * Math.PI) * 110 - q, q * 2, q * 2);
  }
  const done = flies.filter(f => now - f.t >= 520); flies = flies.filter(f => now - f.t < 520);
  for (const f of done) { lidCount[f.to]++; drawLids(); Sound.play("tick"); }
}
const scr = p => { if (is3d()) return scr3(p); const r = cv.getBoundingClientRect(), k = r.width / S; return [r.left + px(p) * k, r.top + py(p) * k, R * k]; };
function petals() {
  if (calm) return; const t = performance.now();
  for (let i = 0; i < 90; i++) parts.push({k: "petal", x: rnd(0, innerWidth), y: -20, vx: rnd(-.4, .9), vy: rnd(1.2, 2.8), t: t + rnd(0, 3500), d: 9000, s: rnd(5, 10), a: rnd(0, 6), c: ["#f6c9cf", "#f2a9b5", "#fbe6e4"][i % 3]});
}

/* ============================================================
   4b. 立體場景（Three.js）：棋墩、棋罐、木台、石燈籠與竹林
   單位：棋盤一格 = 1；棋盤面在 y = 0
   ============================================================ */
const V3 = {ok: false, view: "flat", az: 0, pitch: .78, zoom: 1, cAz: -.5, cPitch: .2, cDist: 34, hover: null};
/* mix：0 = 立體場景，1 = 平面棋盤，中間值為漸變過程 */
V3.mix = 1; V3.tPrev = 0;
const is3d = () => V3.ok && V3.mix < 1;
const ease = t => t * t * t * (t * (t * 6 - 15) + 10), span = (t, a, b) => ease(Math.max(0, Math.min(1, (t - a) / (b - a))));
function stepView(now) {
  const dt = Math.min(50, now - V3.tPrev); V3.tPrev = now; if (!V3.ok) return;
  const goal = V3.view === "flat" ? 1 : 0; if (V3.mix === goal) return;
  V3.mix = calm ? goal : goal ? Math.min(1, V3.mix + dt / 1700) : Math.max(0, V3.mix - dt / 1700);
  paintMix();
}
/* 鏡頭先升到正上方並壓平透視，再讓平面棋盤疊上，最後淡出竹林 */
function paintMix() {
  const m = V3.mix; document.body.classList.toggle("three", m < 1);
  cv.style.opacity = span(m, .55, .85); $("gl").style.opacity = 1 - span(m, .72, 1);
}
const DECK = -2.5, GROUND = -3.4, BH = 17;
const LID = [null, [7.7, -.6], [-7.7, .6]], BOWL = [null, [8.0, 3.6], [-8.0, -3.6]];
/* 各時段的光：d 光源方向、c 光色、i 強度、h 天光、f 霧色 */
const SKY3 = [
  {d: [-.85, .75, -.45], c: "#ffe9cf", i: 2.3, h: "#cfe3ea", hi: 1, f: "#a9bdb8", n: 0},
  {d: [-.15, 1, -.3], c: "#fffaf0", i: 2.7, h: "#dff2d8", hi: .95, f: "#a3c08f", n: 0},
  {d: [.9, .62, -.4], c: "#ff9a52", i: 3.2, h: "#f0b79a", hi: .85, f: "#c77a4c", n: .6},
  {d: [.4, .9, -.6], c: "#a9c0ff", i: 1.5, h: "#6f86c4", hi: .95, f: "#18233d", n: 1}];
let T, ren, scene, cam, sun, hemi, lamp, lampMat, uT = {value: 0}, M = {}, ripples = [], numTex, numKey = "", numPlane, dot, fallLeaves = [], flyPts, dum, ray, frameAvg = 16, pr = 1, lastNow = 0;

function init3d() {
  T = window.THREE; if (!T) return false;
  try { ren = new T.WebGLRenderer({canvas: $("gl"), antialias: true}); } catch (e) { return false; }
  let seed = 7; const rs = (a = 0, b = 1) => { seed = (seed * 16807) % 2147483647; return a + (b - a) * seed / 2147483647; };  /* 固定亂數，構圖每次相同 */
  ren.shadowMap.enabled = true; ren.shadowMap.type = T.PCFSoftShadowMap; ren.toneMapping = T.ACESFilmicToneMapping; ren.toneMappingExposure = .95;
  scene = new T.Scene(); scene.fog = new T.Fog("#a9bdb8", 22, 62); scene.background = new T.Color("#a9bdb8");
  cam = new T.PerspectiveCamera(42, 1, .5, 320); dum = new T.Object3D(); ray = new T.Raycaster();
  pr = Math.min(1.75, devicePixelRatio || 1);

  /* 環境反射：上亮下暗，讓棋子有光澤 */
  const es = new T.Scene(), sg = new T.SphereGeometry(20, 24, 12), sc = [], a = new T.Color("#e6efe6"), b = new T.Color("#2a3325"), q = new T.Color();
  for (let i = 0; i < sg.attributes.position.count; i++) { q.copy(b).lerp(a, Math.max(0, Math.min(1, sg.attributes.position.getY(i) / 24 + .45))); sc.push(q.r, q.g, q.b); }
  sg.setAttribute("color", new T.Float32BufferAttribute(sc, 3)); es.add(new T.Mesh(sg, new T.MeshBasicMaterial({vertexColors: true, side: T.BackSide})));
  const win = new T.Mesh(new T.BoxGeometry(7, .2, 5), new T.MeshBasicMaterial({color: new T.Color(6, 6, 6)})); win.position.set(-5, 12, -6); es.add(win);
  scene.environment = new T.PMREMGenerator(ren).fromScene(es, .02).texture;

  hemi = new T.HemisphereLight("#fff", "#4a4a30", 1); sun = new T.DirectionalLight("#fff", 3); scene.add(hemi, sun, sun.target);
  sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.bias = -.0004; sun.shadow.normalBias = .03; sun.shadow.radius = 3;
  Object.assign(sun.shadow.camera, {left: -13, right: 13, top: 13, bottom: -13, near: 1, far: 70});

  const std = (color, rough = .8, o = {}) => new T.MeshStandardMaterial({color, roughness: rough, envMapIntensity: .35, ...o});
  const add = (geo, mat, x, y, z, cast = true) => { const m = new T.Mesh(geo, mat); m.position.set(x, y, z); m.castShadow = cast; m.receiveShadow = true; scene.add(m); return m; };
  const lathe = (pts, n = 40) => new T.LatheGeometry(pts.map(p => new T.Vector2(p[0], p[1])), n);
  const tex = c => { const t = new T.CanvasTexture(c); t.colorSpace = T.SRGBColorSpace; t.anisotropy = 8; return t; };

  /* 棋墩：面、側面年輪、四隻梔子花形棋腳 */
  V3.topMat = std("#d3b78c", .6, {envMapIntensity: .2}); V3.makeTop = () => { bake(2048, 2); if (V3.topMat.map) V3.topMat.map.dispose(); V3.topMat.map = tex(wood); V3.topMat.needsUpdate = true; S = 0; resize(); };
  const side = (rings) => {
    const k = mk(1024, 180), c = k.getContext("2d"); c.fillStyle = "#d9a656"; c.fillRect(0, 0, 1024, 180);
    for (let i = 0; i < (rings ? 60 : 34); i++) {
      c.strokeStyle = `rgba(132,80,24,${rs(.15, .42)})`; c.lineWidth = rs(.8, 2.6); c.beginPath();
      if (rings) c.arc(512, 620, 440 + i * 12 + rs(-3, 3), 0, 7); else { const y = i * 5.4 + rs(-2, 2); for (let x = 0; x <= 1024; x += 64) c.lineTo(x, y + Math.sin(x / 190 + i * .3) * 2); }
      c.stroke();
    }
    return std("#fff", .6, {map: tex(k)});
  };
  const sA = side(true), sB = side(false); add(new T.BoxGeometry(10, 1.7, 10), [sB, sB, V3.topMat, sB, sA, sA], 0, -.85, 0);
  const leg = lathe([[0, -.8], [.34, -.8], [.5, -.66], [.82, -.4], [.86, -.2], [.7, 0]], 8);
  for (const x of [-3.7, 3.7]) for (const z of [-3.7, 3.7]) add(leg, std("#b98340", .6), x, -1.7, z);

  /* 木台 */
  const pk = mk(512, 64), pc = pk.getContext("2d"); pc.fillStyle = "#fff"; pc.fillRect(0, 0, 512, 64);
  for (let i = 0; i < 26; i++) { pc.strokeStyle = `rgba(60,40,20,${rs(.08, .3)})`; pc.beginPath(); const y = rs(0, 64); for (let x = 0; x <= 512; x += 32) pc.lineTo(x, y + Math.sin(x / 90 + i) * 2.5); pc.stroke(); }
  const deck = new T.InstancedMesh(new T.BoxGeometry(25, .3, 1.52), std("#fff", .78, {map: tex(pk)}), 15); deck.receiveShadow = true; deck.frustumCulled = false;
  for (let i = 0; i < 15; i++) { dum.position.set(rs(-.1, .1), DECK - .15, (i - 7) * 1.58); dum.rotation.set(0, 0, 0); dum.scale.setScalar(1); dum.updateMatrix(); deck.setMatrixAt(i, dum.matrix); deck.setColorAt(i, q.setHSL(rs(.065, .085), rs(.28, .38), rs(.27, .36))); }
  scene.add(deck); add(new T.BoxGeometry(24, .8, 22.5), std("#2c2117", .9), 0, GROUND + .3, 0, false);

  /* 坐墊 */
  const cg = new T.BoxGeometry(5.4, .7, 4.2, 18, 4, 14), cp = cg.attributes.position;
  for (let i = 0; i < cp.count; i++) { const u = cp.getX(i) / 2.7, v = cp.getZ(i) / 2.1, e = (1 - u ** 4) * (1 - v ** 4); cp.setY(i, cp.getY(i) * (.3 + .7 * Math.sqrt(Math.max(0, e)))); cp.setX(i, cp.getX(i) * (1 - .05 * (1 - v * v))); cp.setZ(i, cp.getZ(i) * (1 - .05 * (1 - u * u))); }
  cg.computeVertexNormals(); add(cg, std("#283f6b", .95), 0, DECK + .3, -8.3); add(cg, std("#283f6b", .95), 0, DECK + .3, 8.6);

  /* 棋罐與罐蓋 */
  const urn = std("#6b2f1b", .35), bowl = lathe([[0, 0], [.9, 0], [1.35, .35], [1.6, .95], [1.5, 1.45], [1.25, 1.7], [1.15, 1.66], [1.3, 1.2], [1.2, 1.05], [0, 1.05]]);
  const lid = lathe([[0, 0], [.8, 0], [1.25, .16], [1.5, .46], [1.42, .48], [1.15, .24], [0, .14]]);
  for (const c of [1, 2]) { add(bowl, urn, BOWL[c][0], DECK, BOWL[c][1]); add(lid, urn, LID[c][0], DECK, LID[c][1]); }

  /* 棋子：扁圓球體，白子有蛤殼紋 */
  const sgm = new T.SphereGeometry(.475, 32, 20); sgm.scale(1, .42, 1);
  const uv = sgm.attributes.uv, sp = sgm.attributes.position; for (let i = 0; i < uv.count; i++) uv.setXY(i, sp.getX(i) + .5, sp.getZ(i) + .5);
  const wk = mk(256, 256), wc = wk.getContext("2d"); wc.fillStyle = "#fbf8ee"; wc.fillRect(0, 0, 256, 256);
  for (let i = 0; i < 22; i++) { wc.strokeStyle = `rgba(168,154,118,${rs(.12, .32)})`; wc.lineWidth = rs(1, 3); wc.beginPath(); wc.arc(128, 620 - i * 2, 600 - i * 14, 0, 7); wc.stroke(); }
  const inst = (geo, mat, n, cast = true) => { const m = new T.InstancedMesh(geo, mat, n); m.count = 0; m.castShadow = cast; m.receiveShadow = cast; m.frustumCulled = false; scene.add(m); return m; };
  const blackM = std("#15171a", .38, {envMapIntensity: .8}), whiteM = std("#fff", .28, {map: tex(wk), envMapIntensity: .55});
  const gh = m => { const k = m.clone(); k.transparent = true; k.opacity = .42; k.depthWrite = false; return k; };
  M.s = [null, inst(sgm, blackM, 320), inst(sgm, whiteM, 320)]; M.g = [null, inst(sgm, gh(blackM), 90, false), inst(sgm, gh(whiteM), 90, false)];
  const tg = new T.BoxGeometry(1, .07, 1); M.t = [null, inst(tg, std("#101113", .6), 90), inst(tg, std("#fffdf4", .6, {emissive: "#554f40"}), 90)];
  const flat = (geo, o) => { geo.rotateX(-Math.PI / 2); return [geo, new T.MeshBasicMaterial({transparent: true, depthWrite: false, toneMapped: false, ...o})]; };
  M.a = inst(...flat(new T.RingGeometry(.25, .33, 36), {color: "#ff4326"}), 82, false);
  dot = new T.Mesh(...flat(new T.CircleGeometry(.11, 24), {color: "#e23a1d"})); scene.add(dot);
  for (let i = 0; i < 20; i++) { const r = new T.Mesh(...flat(new T.RingGeometry(.88, 1, 56), {color: "#fff"})); r.visible = false; scene.add(r); ripples.push(r); }
  const nk = mk(1024, 1024); numTex = tex(nk); numPlane = new T.Mesh(...flat(new T.PlaneGeometry(10, 10), {map: numTex})); numPlane.position.y = .415; scene.add(numPlane);
  V3.cursor = new T.LineSegments(new T.EdgesGeometry(new T.BoxGeometry(.98, .42, .98)), new T.LineBasicMaterial({color: "#c22f14"})); scene.add(V3.cursor);

  /* 地面：苔地與碎草 */
  const gk = mk(512, 512), gc = gk.getContext("2d"); gc.fillStyle = "#55683a"; gc.fillRect(0, 0, 512, 512);
  for (let i = 0; i < 5000; i++) { gc.fillStyle = `hsla(${rs(52, 100)},${rs(20, 42)}%,${rs(18, 42)}%,.35)`; gc.beginPath(); gc.ellipse(rs(0, 512), rs(0, 512), rs(1, 7), rs(1, 3), rs(0, 3), 0, 7); gc.fill(); }
  const gt = tex(gk); gt.wrapS = gt.wrapT = T.RepeatWrapping; gt.repeat.set(14, 14);
  const gnd = add(new T.CircleGeometry(80, 48), std("#fff", 1, {map: gt}), 0, GROUND, 0, false); gnd.rotation.x = -Math.PI / 2;

  /* 竹子：竹竿有竹節，竹葉成簇；以頂點著色器隨風搖曳 */
  const wind = (mat, kind) => {
    mat.onBeforeCompile = s => {
      s.uniforms.uT = uT;
      s.vertexShader = "uniform float uT;\n" + s.vertexShader.replace("#include <begin_vertex>", "#include <begin_vertex>\nfloat ph = instanceMatrix[3].x*.35 + instanceMatrix[3].z*.22;\n" + (kind === "leaf"
        ? "transformed.y += sin(uT*1.9+ph*3.+position.x*2.)*.07*position.x; transformed.z += (sin(uT*.8+ph)*.22+sin(uT*2.3+ph*4.)*.05)*position.x;"
        : "float k = position.y/17.; transformed.x += k*k*sin(uT*.8+ph)*.4;"));
    };
    mat.customProgramCacheKey = () => kind + mat.type; return mat;
  };
  const sil = []; for (let y = 0, r; y <= BH; y += 1.3) { r = .27 * (1 - .6 * y / BH); if (y) sil.push([r, y - .07]); sil.push([r * 1.2, y], [r * .97, y + .07]); }
  const bg = lathe(sil, 10), bp = bg.attributes.position, bc = [];
  for (let i = 0; i < bp.count; i++) { const y = bp.getY(i), n = Math.abs(y / 1.3 - Math.round(y / 1.3)) < .02, v = n ? 1.5 : .72 + .28 * y / BH; bc.push(v, v, v * (n ? .85 : 1)); bp.setX(i, bp.getX(i) + (y / BH) ** 2.2 * 1.7); }
  bg.setAttribute("color", new T.Float32BufferAttribute(bc, 3));
  const lp = [], li = []; const leafAt = (x, y, yaw, dip, l) => {
    const i = lp.length / 3, dx = Math.cos(yaw) * Math.cos(dip), dz = Math.sin(yaw) * Math.cos(dip), dy = -Math.sin(dip), sx = -Math.sin(yaw) * .085 * l, sz = Math.cos(yaw) * .085 * l;
    lp.push(x, y, 0, x + dx * l * .35 + sx, y + dy * l * .3, dz * l * .35 + sz, x + dx * l, y + dy * l, dz * l, x + dx * l * .35 - sx, y + dy * l * .3, dz * l * .35 - sz); li.push(i, i + 1, i + 2, i, i + 2, i + 3);
  };
  for (let i = 0; i < 11; i++) leafAt(.15 + i * .16, -i * i * .008, (i % 2 ? 1 : -1) * rs(.3, .95), rs(.25, .85), rs(.75, 1.15));
  const lg = new T.BufferGeometry(); lg.setAttribute("position", new T.Float32BufferAttribute(lp, 3)); lg.setIndex(li); lg.computeVertexNormals();
  const stalks = [];
  for (let k = 0; k < 4000 && stalks.length < 170; k++) {
    const an = rs(-1, 1) * 1.95 - Math.PI / 2, r = 12.5 + rs() ** 1.4 * 30, x = Math.cos(an) * r, z = Math.sin(an) * r;   /* 正前方留給鏡頭 */
    if (Math.abs(x) < 13.4 && Math.abs(z) < 12.6) continue;
    if (z > 1 && Math.abs(x) < 16) continue;
    if (stalks.some(s => (s.x - x) ** 2 + (s.z - z) ** 2 < .9)) continue;
    stalks.push({x, z, s: rs(.72, 1.12), w: rs(.8, 1.35), ry: rs(0, 6.28)});
  }
  const sm = inst(bg, wind(std("#fff", .42, {vertexColors: true, envMapIntensity: .5}), "stalk"), stalks.length); sm.count = stalks.length;
  sm.customDepthMaterial = wind(new T.MeshDepthMaterial({depthPacking: T.RGBADepthPacking}), "stalk");
  const leaves = [[], []];
  stalks.forEach((s, i) => {
    dum.position.set(s.x, GROUND, s.z); dum.rotation.set(0, s.ry, 0); dum.scale.set(s.w, s.s, s.w); dum.updateMatrix(); sm.setMatrixAt(i, dum.matrix);
    sm.setColorAt(i, q.setHSL(rs(.17, .29), rs(.38, .56), rs(.3, .42)));
    for (let k = 0; k < 24; k++) { const t = .26 + .74 * rs() ** .8, bend = t ** 2.2 * 1.7 * s.w; leaves[k % 4 === 0 ? 1 : 0].push([s.x + Math.cos(s.ry) * bend, GROUND + t * BH * s.s, s.z - Math.sin(s.ry) * bend, rs(0, 6.28), rs(-.25, .5), rs(.9, 1.7)]); }
  });
  for (let k = 0; k < 260; k++) { const s = stalks[k % stalks.length]; leaves[0].push([s.x + rs(-1.2, 1.2), GROUND + rs(.1, 1.5), s.z + rs(-1, 1), rs(0, 6.28), rs(.1, .9), rs(.6, 1.1)]); }
  leaves.forEach((L, j) => {
    const m = inst(lg, wind(std("#fff", .6, {side: T.DoubleSide}), "leaf"), L.length, !!j); m.count = L.length; m.receiveShadow = false;
    if (j) m.customDepthMaterial = wind(new T.MeshDepthMaterial({depthPacking: T.RGBADepthPacking, side: T.DoubleSide}), "leaf");
    L.forEach((l, i) => { dum.position.set(l[0], l[1], l[2]); dum.rotation.set(0, l[3], l[4], "YXZ"); dum.scale.setScalar(l[5]); dum.updateMatrix(); m.setMatrixAt(i, dum.matrix); m.setColorAt(i, q.setHSL(rs(.2, .3), rs(.4, .62), rs(.24, .42))); });
  });
  dum.rotation.order = "XYZ";

  /* 飄落的竹葉 */
  const fg = new T.BufferGeometry(); fg.setAttribute("position", new T.Float32BufferAttribute([-.34, 0, 0, 0, .03, .06, .42, 0, 0, 0, .03, -.06], 3)); fg.setIndex([0, 1, 2, 0, 2, 3]); fg.computeVertexNormals();
  M.f = inst(fg, std("#b5ad4c", .7, {side: T.DoubleSide}), 34);
  for (let i = 0; i < 34; i++) fallLeaves.push({x: rs(-14, 14), y: rs(DECK, 12), z: rs(-13, 8), a: rs(0, 6), v: rs(.5, 1), rest: 0});

  /* 石燈籠與石頭 */
  const st = std("#83857b", .95), lx = -7.6, lz = -12.9, cyl = (r1, r2, h, y, n = 6, m = st) => add(new T.CylinderGeometry(r1, r2, h, n), m, lx, GROUND + y, lz);
  cyl(1.1, 1.3, .5, .25); cyl(.42, .52, 2.1, 1.5, 12); cyl(1.05, .6, .45, 2.75); lampMat = std("#4a3b22", .6, {emissive: "#ffb04a", emissiveIntensity: 0}); cyl(.62, .62, .95, 3.4, 6, lampMat);
  for (let i = 0; i < 6; i++) { const t = i * Math.PI / 3; add(new T.BoxGeometry(.16, .95, .16), st, lx + Math.sin(t) * .66, GROUND + 3.4, lz + Math.cos(t) * .66); }
  cyl(.3, 1.45, .75, 4.25); add(new T.SphereGeometry(.28, 12, 10), st, lx, GROUND + 4.8, lz);
  lamp = new T.PointLight("#ffab52", 0, 34, 1.5); lamp.position.set(lx + .4, GROUND + 4.2, lz + 1.6); scene.add(lamp);
  for (const [x, z, s] of [[-10.2, -13.2, 1.3], [-11.8, -12.6, .8], [5.5, -13.4, 1.5], [7.6, -13, .9], [14.2, -4, 1.4], [-14.4, 2.2, 1.2]]) {
    const g0 = new T.IcosahedronGeometry(s, 2), p0 = g0.attributes.position;
    for (let i = 0; i < p0.count; i++) { const x0 = p0.getX(i), y0 = p0.getY(i), z0 = p0.getZ(i), k = 1 + .13 * Math.sin(x0 * 3.1 / s + s * 9) + .1 * Math.sin(z0 * 4.3 / s + y0 * 2); p0.setXYZ(i, x0 * k * 1.2, y0 * k * .7, z0 * k); }
    g0.computeVertexNormals(); add(g0, std("#6f7568", .95), x, GROUND + s * .25, z);
  }
  /* 螢火蟲 */
  const fp = []; for (let i = 0; i < 46; i++) fp.push(rs(-14, 14), rs(GROUND + .5, 5), rs(-14, 5));
  const fgp = new T.BufferGeometry(); fgp.setAttribute("position", new T.Float32BufferAttribute(fp, 3)); fgp.userData = fp.slice();
  const fk = mk(64, 64), fc = fk.getContext("2d"), rg = fc.createRadialGradient(32, 32, 0, 32, 32, 32); rg.addColorStop(0, "#fffde0"); rg.addColorStop(.18, "rgba(220,255,130,.9)"); rg.addColorStop(1, "rgba(180,230,80,0)"); fc.fillStyle = rg; fc.fillRect(0, 0, 64, 64);
  flyPts = new T.Points(fgp, new T.PointsMaterial({map: new T.CanvasTexture(fk), size: .7, transparent: true, depthWrite: false, blending: T.AdditiveBlending, fog: false})); flyPts.frustumCulled = false; scene.add(flyPts);

  V3.makeTop(); V3.ok = true; bind3d(); return true;
}

const bx = p => p % N - 4, bz = p => (p / N | 0) - 4;
/* 罐蓋中第 i 顆提子的位置 */
const lidPos = (c, i) => { const lay = i / 8 | 0, k = i % 8, a = k * 2.4 + lay, r = k ? .34 + .09 * k - lay * .03 : 0; return [LID[c][0] + Math.cos(a) * r, DECK + .36 + lay * .27 + (k ? r * .12 : .04), LID[c][1] + Math.sin(a) * r]; };
function put(m, x, y, z, s = 1, rx = 0, ry = 0, rz = 0) { if (m.count >= m.instanceMatrix.count) return; dum.position.set(x, y, z); dum.rotation.set(rx, ry, rz); dum.scale.setScalar(s); dum.updateMatrix(); m.setMatrixAt(m.count++, dum.matrix); }

function light3(now) {
  const f = Math.min(2.999, day * 3), i = f | 0, k = f - i, a = SKY3[i], b = SKY3[i + 1], m = (u, v) => u + (v - u) * k, c = new T.Color();
  const d = new T.Vector3(...a.d.map((v, j) => m(v, b.d[j]))).normalize().multiplyScalar(34); sun.position.copy(d);
  sun.color.set(a.c).lerp(c.set(b.c), k); sun.intensity = m(a.i, b.i); hemi.color.set(a.h).lerp(c.set(b.h), k); hemi.intensity = m(a.hi, b.hi);
  scene.fog.color.set(a.f).lerp(c.set(b.f), k); scene.background.copy(scene.fog.color);
  const n = m(a.n, b.n), fl = calm ? 1 : .93 + .05 * Math.sin(now / 130) + .04 * Math.sin(now / 57);
  lamp.intensity = n * 95 * fl; lampMat.emissiveIntensity = n * 3 * fl; flyPts.material.opacity = Math.max(0, (day - .72) / .28); flyPts.visible = day > .72;
}

function camera3(now, dt) {
  const w = innerWidth, h = innerHeight, r = $("wrap").getBoundingClientRect(), menu = G.phase === "menu", e = calm ? 1 : 1 - Math.exp(-dt / 380);
  const P = menu ? .24 : V3.pitch, A = menu ? (calm ? -.3 : Math.sin(now / 9000) * .4 - .1) : V3.az;
  const fpx = h / 2 / Math.tan(42 * Math.PI / 360), half = w < 821 ? 5.5 : 7.1;
  const D = (half * fpx / (r.width / 2) + 5 * Math.cos(P)) * (menu ? 1.05 : V3.zoom);
  V3.cAz += (A - V3.cAz) * e; V3.cPitch += (P - V3.cPitch) * e; V3.cDist += (D - V3.cDist) * e;
  /* 漸變：俯角轉為 90°、視野收窄成近似正投影，且棋盤大小對齊平面棋盤 */
  const f = span(V3.mix, 0, .8), L = (a, b) => a + (b - a) * f, rad = Math.PI / 360;
  const inv = L(1 / Math.tan(42 * rad), 1 / Math.tan(9 * rad)), px1 = L(fpx / V3.cDist, r.width / 10), dist = h / 2 * inv / px1;
  const pit = L(V3.cPitch, Math.PI / 2 - .0002), az = L(V3.cAz, 0);
  cam.fov = Math.atan(1 / inv) / rad; cam.near = .5 + f * 8; scene.fog.near = dist + 1; scene.fog.far = dist + 42;
  const cp = Math.cos(pit), sh = bump > now && !calm ? (bump - now) / 160 * .035 : 0;
  cam.position.set(Math.sin(az) * cp * dist, Math.sin(pit) * dist + Math.sin(now) * sh, Math.cos(az) * cp * dist);
  cam.lookAt(0, menu ? 1.5 : -.5 * cp, 0); cam.aspect = w / h;
  cam.setViewOffset(w, h, w / 2 - (r.left + r.width / 2), h / 2 - (r.top + r.height * (.5 + .07 * cp)), w, h); cam.updateMatrixWorld();
}

function draw3d(now) {
  const dt = Math.min(100, now - lastNow || 16); lastNow = now;
  frameAvg += (dt - frameAvg) * .04; if (frameAvg > 42 && pr > .7) { pr *= .8; frameAvg = 24; V3.w = 0; }   /* 速度不足時自動降低解析度 */
  if (V3.w !== innerWidth || V3.h !== innerHeight) { V3.w = innerWidth; V3.h = innerHeight; ren.setPixelRatio(pr); ren.setSize(V3.w, V3.h, false); }
  if (!calm) uT.value = now / 1000;
  light3(now); camera3(now, dt);
  const st = shown(), live = viewing() === null, ended = G.phase === "score" || G.phase === "over";
  for (const m of [...M.s, ...M.g, ...M.t, M.a, M.f]) if (m) m.count = 0;

  const stone = (p, c) => {
    let y = .2, rx = 0, rz = 0, ox = 0, oz = 0; const d = drops.get(p);
    if (d) {
      const t = (now - d) / DROP; if (t < 0) return;
      if (t < 1) { const z = 1 - t * t * t; y += z * 4.2; rx = z * .5; rz = -z * .35; }
      else if (t < 2.6) { const u = (t - 1) / 1.6; y += Math.abs(Math.sin(u * Math.PI * 2)) * .13 * (1 - u); rx = Math.sin(u * 16) * .09 * (1 - u); rz = Math.cos(u * 14) * .07 * (1 - u); }
      else drops.delete(p);
    } else if (nudge && nudge.p !== p) {
      const u = (now - nudge.t) / 280, dx = bx(p) - bx(nudge.p), dz = bz(p) - bz(nudge.p), q = Math.hypot(dx, dz);
      if (u >= 0 && u < 1 && q < 2.3) { const k = Math.sin(u * Math.PI * 3) * (1 - u) * .05 / q; ox = dx / q * k; oz = dz / q * k; y += Math.abs(k) * .7; }
    }
    put(ended && live && G.dead.has(p) ? M.g[c] : M.s[c], bx(p) + ox, y, bz(p) + oz, 1, rx, p * 1.7, rz);
  };
  for (let p = 0; p < NN; p++) if (st.b[p]) stone(p, st.b[p]);
  for (const p of [...drops.keys()]) if (!st.b[p]) drops.delete(p);
  ghosts = ghosts.filter(h => h.t > now); for (const h of ghosts) stone(h.p, h.c);
  for (const f of flies) {                                                  /* 提子以拋物線飛進罐蓋 */
    const u = (now - f.t) / 520; if (u < 0 || u > 1) continue; const e = u * u * (3 - 2 * u), l = lidPos(f.to, f.i);
    put(M.s[f.c], bx(f.p) + (l[0] - bx(f.p)) * e, .2 + (l[1] - .2) * u * u + Math.sin(u * Math.PI) * 3.2, bz(f.p) + (l[2] - bz(f.p)) * e, 1, u * 9, 0, u * 5);
  }
  for (const c of [1, 2]) {
    for (let i = 0; i < Math.min(60, lidCount[c]); i++) { const l = lidPos(c, i); put(M.s[3 - c], l[0], l[1], l[2], 1, Math.sin(i * 5) * .22, i, Math.cos(i * 3) * .22); }
    for (let i = 0; i < 30; i++) { const a = i * 2.4, r = Math.sqrt(i / 30) * 1.0; put(M.s[c], BOWL[c][0] + Math.cos(a) * r, DECK + 1.3 + Math.sin(i * 7) * .08, BOWL[c][1] + Math.sin(a) * r, 1, Math.sin(i * 5) * .4, 0, Math.cos(i * 3) * .4); }
  }
  if (hover >= 0 && canPlay() && !st.b[hover]) put(M.g[st.turn], bx(hover), .2, bz(hover));
  V3.cursor.visible = kb && hover >= 0; if (V3.cursor.visible) V3.cursor.position.set(bx(hover), .2, bz(hover));

  /* 地盤、形勢、叫吃、最後一手 */
  if (ended && G.score && live) for (let p = 0; p < NN; p++) if (G.score.own[p]) {
    const k = calm ? 1 : Math.max(0, Math.min(1, (now - terrT - Math.hypot(bx(p), bz(p)) * 90) / 300)); if (!k) continue;
    put(M.t[G.score.own[p]], bx(p), (G.dead.has(p) ? .44 : .03) + Math.sin(k * Math.PI) * .6, bz(p), .34 * k, 0, (1 - k) * 3);
  }
  if (est) {
    const k = Math.min(1, (now - est.t) / 300, (est.t + 5000 - now) / 400);
    if (k <= 0 && now > est.t + 300) est = null; else if (k > 0) for (let p = 0; p < NN; p++) { const v = est.o[p]; if (Math.abs(v) > .25) put(M.t[v > 0 ? 1 : 2], bx(p), st.b[p] ? .44 : .03, bz(p), .42 * Math.abs(v) * k); }
  }
  if ($("oAtari").checked && G.phase === "play") { const k = calm ? .5 : (Math.sin(now / 260) + 1) / 2; M.a.material.opacity = .55 + k * .45; for (const p of G.atari) if (!drops.has(p)) put(M.a, bx(p), .41, bz(p), .95 + k * .22); }
  const nums = $("oNum").checked; dot.visible = !nums && st.m !== null && !!st.b[st.m] && !drops.has(st.m);
  if (dot.visible) { dot.position.set(bx(st.m), .412, bz(st.m)); dot.material.color.set(st.b[st.m] === 1 ? "#ffc94a" : "#d8321a"); }
  numPlane.visible = nums; if (nums) drawNums(st);
  rings = rings.filter(r => now - r.t < r.d);
  ripples.forEach((m, i) => { const r = rings[i], u = r ? (now - r.t) / r.d : -1; m.visible = u >= 0; if (!m.visible) return; m.position.set(bx(r.p), .02, bz(r.p)); m.scale.setScalar(.48 + r.s * 1.25 * (1 - (1 - u) ** 3)); m.material.color.set(`rgb(${r.c})`); m.material.opacity = (1 - u) * .75; });

  /* 落葉與螢火蟲 */
  const s = calm ? 0 : dt / 1000;
  fallLeaves.forEach((l, i) => {
    const on = Math.abs(l.x) < 12.4 && Math.abs(l.z) < 11.6, floor = (on ? DECK : GROUND) + .03, hit = Math.abs(l.x) < 5.3 && Math.abs(l.z) < 5.3;
    if (l.y > floor) { l.y -= l.v * s * .9; l.x += (Math.sin(now / 900 + l.a) * .9 + .25) * s; l.z += Math.cos(now / 1100 + l.a * 2) * .6 * s; if (hit && l.y < .8) l.x += 2.5 * s * Math.sign(l.x || 1); l.rest = 0; }
    else if ((l.rest += s) > 9) { l.y = rnd(9, 14); l.x = rnd(-14, 13); l.z = rnd(-13, 8); }
    if (hit && l.y < .8) return;
    const air = l.y > floor ? 1 : 0; put(M.f, l.x, l.y, l.z, 1, air * Math.sin(now / 500 + l.a) * .9, l.a + air * now / 1500, air * Math.cos(now / 420 + l.a) * .7);
  });
  if (flyPts.visible) { const o = flyPts.geometry.userData, a = flyPts.geometry.attributes.position; for (let i = 0; i < a.count; i++) a.setXYZ(i, o[i * 3] + Math.sin(now / 1900 + i * 2) * 1.3, o[i * 3 + 1] + Math.sin(now / 1300 + i) * .7, o[i * 3 + 2] + Math.cos(now / 2300 + i * 3) * 1.2); a.needsUpdate = true; flyPts.material.size = .55 + .2 * Math.sin(now / 400); }
  drawNigiri3(now);
  for (const m of [...M.s, ...M.g, ...M.t, M.a, M.f]) if (m) m.instanceMatrix.needsUpdate = true;
  ren.render(scene, cam);
}
function drawNums(st) {
  const end = viewing() ?? G.hist.length - 1, key = G.gen + "/" + end + "/" + [...drops.keys()]; if (key === numKey) return; numKey = key;
  const k = numTex.image, c = k.getContext("2d"), num = {}; c.clearRect(0, 0, 1024, 1024);
  for (let i = 1; i <= end; i++) if (G.hist[i].m !== null) num[G.hist[i].m] = i;
  c.font = "700 40px sans-serif"; c.textAlign = "center"; c.textBaseline = "middle";
  for (const p in num) if (st.b[p] && !drops.has(+p)) { c.fillStyle = +p === st.m ? (st.b[p] === 1 ? "#ff8a70" : "#c8270f") : st.b[p] === 1 ? "#fff" : "#1a1a1a"; c.fillText(num[p], (bx(+p) + 5) * 102.4, (bz(+p) + 5) * 102.4 + 2); }
  numTex.needsUpdate = true;
}
/* 棋盤點 → 螢幕座標；螢幕座標 → 棋盤點 */
function scr3(p) { const a = new T.Vector3(bx(p), .2, bz(p)).project(cam), b = new T.Vector3(bx(p) + .47, .2, bz(p)).project(cam), X = v => (v.x + 1) / 2 * innerWidth; return [X(a), (1 - a.y) / 2 * innerHeight, Math.abs(X(b) - X(a))]; }
function locate3(e) {
  ray.setFromCamera(new T.Vector2(e.clientX / innerWidth * 2 - 1, 1 - e.clientY / innerHeight * 2), cam);
  const o = ray.ray.origin, d = ray.ray.direction, k = (.15 - o.y) / d.y; if (k < 0) return -1;
  const x = Math.round(o.x + d.x * k + 4), y = Math.round(o.z + d.z * k + 4); return x < 0 || y < 0 || x > 8 || y > 8 ? -1 : y * N + x;
}
/* 拖曳旋轉、滾輪縮放、點擊落子 */
function bind3d() {
  const c = $("gl"); let dn = null;
  c.addEventListener("pointerdown", e => { if (e.isPrimary && e.button === 0) dn = {x: e.clientX, y: e.clientY, az: V3.az, p: V3.pitch, mv: false}; });
  addEventListener("pointermove", e => {
    if (!is3d()) return;
    if (dn && e.isPrimary) {
      const dx = e.clientX - dn.x, dy = e.clientY - dn.y; if (!dn.mv && Math.hypot(dx, dy) > 8) { dn.mv = true; try { c.setPointerCapture(e.pointerId); } catch (_) {} }
      if (dn.mv) { hover = -1; V3.az = Math.max(-.75, Math.min(.75, dn.az - dx * .006)); V3.pitch = Math.max(.3, Math.min(1.54, dn.p + dy * .005)); c.style.cursor = "grabbing"; return; }
    }
    if (e.pointerType === "mouse") { if (e.target === c) { hover = locate3(e); kb = false; c.style.cursor = hover >= 0 ? "pointer" : "grab"; } else if (!kb) hover = -1; }
  });
  c.addEventListener("pointerup", e => { if (dn && !dn.mv) { kb = false; hover = -1; act(locate3(e)); } dn = null; });
  c.addEventListener("pointercancel", () => dn = null);
  c.addEventListener("wheel", e => { e.preventDefault(); V3.zoom = Math.max(.55, Math.min(1.4, V3.zoom * Math.exp(e.deltaY * .001))); }, {passive: false});
  c.addEventListener("webglcontextlost", e => { e.preventDefault(); V3.ok = false; setView("flat"); });
}
function setView(v) {
  if (v !== "flat" && !V3.ok) v = "flat";
  V3.view = v; V3.az = 0; V3.zoom = 1; V3.pitch = v === "top" ? 1.54 : innerWidth < 821 ? .9 : .74; hover = -1;
  if (!V3.ok) { V3.mix = 1; paintMix(); }
  for (const b of document.querySelectorAll("[data-view]")) { b.setAttribute("aria-pressed", b.dataset.view === v); if (b.dataset.view !== "flat") b.disabled = !V3.ok; }
  $("vHint").textContent = !V3.ok ? "此裝置無法顯示立體場景，已改用平面棋盤" : v === "flat" ? "" : "拖曳可旋轉視角，滾輪可縮放";
}

/* ============================================================
   4c. 猜先（抓子）：握一把白子，另一方以 1 或 2 顆黑子猜單雙
   座標沿用立體場景：x 向右、z 向下、y 為高度，棋盤中心為原點
   ============================================================ */
let NG = null;                                        /* {n 顆數, guess, st 階段, t 起始, d 長度} */
const smooth = t => t * t * (3 - 2 * t), clamp01 = t => Math.max(0, Math.min(1, t));
const ngBowl = c => is3d() ? [BOWL[c][0], DECK + 1.5, BOWL[c][1]] : [0, 0, c === 1 ? 7 : -7];
function ngU(now) { return clamp01((now - NG.t) / NG.d); }

/* 手的路徑：[時間, x, y, z, 握拳程度, 前傾] */
function handPose(now) {
  const u = ngU(now), b = ngBowl(2), REST = [0, 0, -.7, 1, 0]; let K;
  if (NG.st === "grab") K = [[0, b[0] + 1, 12, b[2] - 9, 0, 0], [.26, b[0], b[1] + 2.6, b[2] - .6, 0, .25], [.38, b[0], b[1] + .75, b[2] - .9, .3, .3], [.5, b[0], b[1] + .55, b[2] - .9, 1, .2], [.66, b[0] + 1.2, b[1] + 4.6, b[2], 1, .1], [.9, 0, 1.5, -.7, 1, 0], [1, ...REST]];
  else if (NG.st === "hold" || NG.st === "bet") { const w = calm ? 0 : Math.sin(now / 420) * .05; return {x: w, y: Math.abs(w) * .5, z: -.7, c: 1, r: 0}; }
  else if (NG.st === "open") K = [[0, ...REST], [.3, 0, .75, -.8, .35, -.05], [.5, 0, 1.5, -1.6, 0, -.12], [1, -1, 12, -13, 0, 0]];
  else return null;
  let i = 0; while (i < K.length - 2 && u > K[i + 1][0]) i++;
  const A = K[i], B = K[i + 1], e = smooth(clamp01((u - A[0]) / (B[0] - A[0]))), m = j => A[j] + (B[j] - A[j]) * e;
  return {x: m(1), y: m(2), z: m(3), c: m(4), r: m(5)};
}
/* 攤開時的位置、兩兩排列後的位置 */
const ngPile = i => { const a = i * 2.4 + .5, r = .57 * Math.sqrt(i); return [Math.cos(a) * r, -.5 + Math.sin(a) * r]; };
const ngPair = i => [((i >> 1) - (Math.ceil(NG.n / 2) - 1) / 2) * 1.12, -1.2 + (i & 1) * 1.0];
const ngBet = i => [NG.guess === 1 ? 0 : i ? .56 : -.56, 2.7];
function ngStones(now) {
  const u = ngU(now), out = [], st = NG.st, fly = (c, i, p) => {
    const e = clamp01(u * 1.5 - i * .035), b = ngBowl(c), k = smooth(e); if (e >= 1) return;
    out.push({c, x: p[0] + (b[0] - p[0]) * k, y: .2 + (b[1] - .2) * e * e + Math.sin(e * Math.PI) * 3, z: p[1] + (b[2] - p[1]) * k, rx: e * 7});
  };
  if (st !== "grab" && st !== "hold" && st !== "bet") for (let i = 0; i < NG.n; i++) {
    const a = ngPile(i), b = ngPair(i);
    if (st === "open") { const k = smooth(clamp01((u - .12) / .4)), q = .35 + .65 * k; out.push({c: 2, x: a[0] * q, y: .2 + (i % 3) * .3 * (1 - k), z: -.5 + (a[1] + .5) * q, rx: (1 - k) * .4}); }
    else if (st === "count") { const s = ((i >> 1) + .1) / (Math.ceil(NG.n / 2) + .6), k = smooth(clamp01((u - s) * (Math.ceil(NG.n / 2) + .6) / .75)); out.push({c: 2, x: a[0] + (b[0] - a[0]) * k, y: .2 + Math.sin(k * Math.PI) * .75, z: a[1] + (b[1] - a[1]) * k, rx: 0}); }
    else if (st === "show") out.push({c: 2, x: b[0], y: .2, z: b[1], rx: 0, odd: NG.n % 2 === 1 && i === NG.n - 1});
    else if (st === "back") fly(2, i, b);
  }
  if (NG.guess && st !== "hold") for (let i = 0; i < NG.guess; i++) {
    const p = ngBet(i);
    if (st === "back") { fly(1, i, p); continue; }
    const t = st === "bet" ? (now - NG.t - i * 260) / DROP : 9; if (t < 0) continue;
    out.push({c: 1, x: p[0], y: .2 + (t < 1 ? (1 - t * t * t) * 4 : 0), z: p[1], rx: t < 1 ? (1 - t) * .5 : 0});
  }
  return out;
}

/* 立體的手：手掌、四指兩節、拇指、袖子 */
let hand = null;
function buildHand() {
  const G3 = T.Group, skin = new T.MeshStandardMaterial({color: "#d99f78", roughness: .62, envMapIntensity: .35}), nailM = new T.MeshStandardMaterial({color: "#f0c8b2", roughness: .35, envMapIntensity: .4});
  const cloth = new T.MeshStandardMaterial({color: "#34505a", roughness: .95, side: T.DoubleSide, envMapIntensity: .3}), cuff = new T.MeshStandardMaterial({color: "#e9e4d6", roughness: .9, side: T.DoubleSide});
  const mesh = (g, m, par) => { const k = new T.Mesh(g, m); k.castShadow = k.receiveShadow = true; par.add(k); return k; };
  const soft = (a, b, c, p) => { const g = new T.SphereGeometry(1, 36, 24), q = g.attributes.position; for (let i = 0; i < q.count; i++) { const f = v => Math.sign(v) * Math.abs(v) ** p; q.setXYZ(i, f(q.getX(i)) * a, f(q.getY(i)) * b, f(q.getZ(i)) * c); } g.computeVertexNormals(); return g; };
  const bone = (r, l) => { const g = new T.CapsuleGeometry(r, l, 8, 18); g.rotateX(Math.PI / 2); g.translate(0, 0, l / 2); return g; };
  const h = hand = new G3(); h.fingers = []; const body = new G3(); h.add(body);
  const palm = mesh(soft(1.62, .72, 1.6, .72), skin, body); palm.position.set(0, 1.12, -.1);
  [[-1.18, .95, .36], [-.4, 1.12, .41], [.4, 1.2, .42], [1.18, 1.08, .41]].forEach(([x, l, r]) => {
    const a = new G3(), b = new G3(), c = new G3(); a.position.set(x, 1.22, 1.12); body.add(a); mesh(bone(r, l), skin, a); b.position.z = l; a.add(b); mesh(bone(r * .94, l * .72), skin, b);
    c.position.z = l * .72; b.add(c); mesh(bone(r * .88, l * .42), skin, c); const n = mesh(new T.SphereGeometry(r * .62, 14, 10), nailM, c); n.scale.set(1, .35, 1.25); n.position.set(0, r * .72, l * .42); n.castShadow = false;
    h.fingers.push([a, b, c]);
  });
  const t1 = new G3(), t2 = new G3(); t1.position.set(1.35, .85, -.35); body.add(t1); mesh(bone(.46, 1.0), skin, t1); t2.position.z = 1.0; t1.add(t2); mesh(bone(.4, .7), skin, t2); h.thumb = [t1, t2];
  const arm = new G3(); arm.position.set(0, 1.2, -1.2); arm.rotation.x = .4; body.add(arm);
  const wr = mesh(new T.CylinderGeometry(1.0, 1.12, 3, 24), skin, arm); wr.rotation.x = Math.PI / 2; wr.position.z = -.9; wr.scale.z = .72;
  const sleeve = (r1, r2, l, z, m) => { const s = mesh(new T.CylinderGeometry(r1, r2, l, 32, 1, true), m, arm); s.rotation.x = Math.PI / 2; s.position.z = z - l / 2; s.scale.z = .74; };
  sleeve(1.5, 3.1, 16, -1.5, cloth); sleeve(1.36, 1.5, 1.2, -1.25, cuff);
  h.scale.setScalar(.88); h.visible = false; scene.add(h);
}
function drawNigiri3(now) {
  if (hand) hand.visible = false; if (!NG) return;
  const p = handPose(now);
  if (p) {
    if (!hand) buildHand(); hand.visible = true; hand.position.set(p.x, p.y, p.z); hand.rotation.x = p.r;
    const L = (a, b) => a + (b - a) * p.c;
    hand.fingers.forEach((f, i) => { f[0].rotation.set(L(.12, 1.0), L((i - 1.5) * .1, 0), 0); f[1].rotation.x = L(.12, 1.55); f[2].rotation.x = L(.1, 1.1); });
    hand.thumb[0].rotation.set(L(.2, .35), L(.65, -.25), 0); hand.thumb[1].rotation.set(L(.05, .3), L(-.25, -1.0), 0);
  }
  for (const s of ngStones(now)) { put(M.s[s.c], s.x, s.y, s.z, 1, s.rx, s.x * 3); if (s.odd) { M.a.material.opacity = .95; put(M.a, s.x, .41, s.z, 1.15 + .15 * Math.sin(now / 180)); } }
}
/* 平面棋盤版的手與棋子 */
function drawNigiri2(now) {
  if (!NG) return; const X = x => MG + (x + 4) * CELL, Y = z => MG + (z + 4) * CELL;
  for (const s of ngStones(now)) {
    const im = spr[s.c === 1 ? 1 : 2], h = Math.max(0, s.y - .2), w = im.width * (1 + h * .12);
    g.fillStyle = "rgba(28,18,4,.3)"; g.beginPath(); g.arc(X(s.x) + R * (.12 + h * .3), Y(s.z) + R * (.2 + h * .4), R, 0, 7); g.fill();
    g.drawImage(im, X(s.x) - w / 2, Y(s.z) - w / 2, w, w);
    if (s.odd) { g.strokeStyle = "#d63a24"; g.lineWidth = CELL * .06; g.beginPath(); g.arc(X(s.x), Y(s.z), R * (1.08 + .06 * Math.sin(now / 180)), 0, 7); g.stroke(); }
  }
  const p = handPose(now); if (!p) return; const k = CELL * .88 * (1 + Math.max(0, p.y) * .03);
  const shape = () => {
    const rr = (x, y, w, h, r) => { g.beginPath(); g.moveTo(x + r, y); g.arcTo(x + w, y, x + w, y + h, r); g.arcTo(x + w, y + h, x, y + h, r); g.arcTo(x, y + h, x, y, r); g.arcTo(x, y, x + w, y, r); g.closePath(); g.fill(); g.stroke(); };
    const open = 1 - p.c; rr(-1, -3.6, 2, 3, .5);
    [[-1.2, 1.5], [-.4, 1.95], [.4, 2.1], [1.2, 1.8]].forEach(([x, l]) => rr(x - .4, .5, .8, 1.35 + l * open, .4));
    g.save(); g.translate(1.45, -.5); g.rotate(-.5 * open + .25 * p.c); rr(-.42, -.2, .84, 1.7 + .5 * open, .42); g.restore();
    rr(-1.65, -1.5, 3.3, 2.75, .85);
  };
  g.save(); g.lineWidth = .05; g.translate(X(p.x) + CELL * (.15 + p.y * .12), Y(p.z) + CELL * (.25 + p.y * .15)); g.scale(k, k); g.fillStyle = "rgba(28,18,4,.28)"; g.strokeStyle = "rgba(0,0,0,0)"; shape(); g.restore();
  g.save(); g.translate(X(p.x), Y(p.z)); g.scale(k, k); g.lineWidth = .05; g.fillStyle = "#dfa67f"; g.strokeStyle = "#a86f4b"; shape();
  g.fillStyle = "#e9e4d6"; g.beginPath(); g.moveTo(-1.5, -2.2); g.lineTo(1.5, -2.2); g.lineTo(1.6, -2.8); g.lineTo(-1.6, -2.8); g.fill();
  g.fillStyle = "#34505a"; g.beginPath(); g.moveTo(-1.65, -2.5); g.lineTo(1.65, -2.5); g.lineTo(3.4, -16); g.lineTo(-3.4, -16); g.fill(); g.restore();
}

/* 流程：抓子 → 猜 → 開手 → 兩兩數子 → 公布 → 收子 → 開局 */
async function nigiri() {
  const gen = G.gen, two = G.mode === "two", wait = ms => new Promise(r => setTimeout(r, ms)), live = () => gen === G.gen;
  const stage = (st, d) => { if (calm && st !== "show") d = 1; NG.st = st; NG.t = performance.now(); NG.d = d; return wait(d); };
  const row = on => { $("bOdd").disabled = $("bEven").disabled = !on; };
  const holder = two ? "玩家一" : "電腦", guesser = two ? "玩家二" : "你";
  NG = {n: 5 + Math.floor(Math.random() * 10), guess: 0};                    /* 5～14 顆，單雙機率各半；猜之前就已決定 */
  row(false); say("猜先", `${holder}正在抓一把白子…`);
  for (const t of [1080, 1170, 1250, 1370, 1460, 1600]) setTimeout(() => live() && !calm && Sound.play("tick"), t);
  await stage("grab", 2800); if (!live()) return;
  Sound.play("undo"); stage("hold", 1);
  say(two ? "玩家二請猜：單數還是雙數？" : "你猜白子是單數還是雙數？", "猜單放 1 顆黑子，猜雙放 2 顆。猜對執黑先下。"); row(true);
  const guess = await new Promise(r => { $("bOdd").onclick = () => r(1); $("bEven").onclick = () => r(2); }); if (!live()) return;
  row(false); NG.guess = guess; say(`${guesser}猜${guess === 1 ? "單" : "雙"}數`, `放上 ${guess} 顆黑子`);
  for (let i = 0; i < guess; i++) setTimeout(() => live() && Sound.play("stone", 1), DROP + i * 260);
  await stage("bet", 1100); if (!live()) return;
  say("開手", `${holder}攤開手中的白子`); setTimeout(() => live() && Sound.play("stone", 2), calm ? 0 : 330);
  await stage("open", 1300); if (!live()) return;
  const n = NG.n, cols = Math.ceil(n / 2), step = 340, total = (cols + .6) * step;
  for (let k = 0; k < cols; k++) setTimeout(() => { if (!live()) return; Sound.play("tick"); say(`數子：${Math.min(n, k * 2 + 2)}`, "每兩顆排成一對"); }, calm ? 0 : (k + .85) * step);
  await stage("count", total); if (!live()) return;
  const odd = n % 2 === 1, hit = odd === (guess === 1), B = hit ? guesser : holder;
  if (two) G.names = hit ? ["", "玩家二", "玩家一"] : ["", "玩家一", "玩家二"]; else G.me = hit ? 1 : 2;
  say(`${n} 顆，${odd ? "單" : "雙"}數。${guesser}猜${hit ? "對" : "錯"}了`, `${B}執黑先下`); Sound.play(hit || two ? "atari" : "pass"); refresh();
  await stage("show", 2400); if (!live()) return;
  for (let i = 0; i < 5; i++) setTimeout(() => live() && Sound.play("tick"), 380 + i * 60);
  await stage("back", 1000); if (!live()) return;
  NG = null; G.phase = "play"; refresh(); prompt_(); next();
}

/* ============================================================
   5. 對局流程
   ============================================================ */
const G = {phase: "menu", hist: [], dead: new Set(), atari: [], score: null, mode: "ai", lv: 1, me: 1, komi: KOMI, busy: false, gen: 0, view: null};
const blank = () => ({b: new Array(NN).fill(0), turn: 1, caps: [0, 0, 0], m: null, passes: 0});
G.hist = [blank()];
const cur = () => G.hist[G.hist.length - 1], cname = c => c === 1 ? "黑方" : "白方";
const viewing = () => G.view, shown = () => G.hist[G.view ?? G.hist.length - 1], movesAt = i => i;
const coord = p => "ABCDEFGHJ"[p % N] + (9 - (p / N | 0));
const aiTurn = () => G.mode === "ai" && cur().turn !== G.me;
const canPlay = () => G.phase === "play" && !G.busy && !aiTurn();
const seenKeys = () => new Set(G.hist.map(h => keyOf(h.b)));
const lidCount = [0, 0, 0];

function drawLids() {
  for (const c of [1, 2]) {
    const l = $("lid" + c), n = Math.min(14, lidCount[c]);
    while (l.children.length > n) l.lastChild.remove();
    while (l.children.length < n) { const i = document.createElement("i"); i.className = "s" + (3 - c); l.append(i); }
    $("c" + c).textContent = lidCount[c];
  }
}
function syncLids() { flies = []; const s = shown(); lidCount[1] = s.caps[1]; lidCount[2] = s.caps[2]; drawLids(); }
function say(m, s = "") { $("msg").textContent = m; $("sub").textContent = s; }
function refresh() {
  const s = cur(), play = G.phase === "play"; G.atari = [];
  if (play) { const seen = new Set(); for (let p = 0; p < NN; p++) if (s.b[p] && !seen.has(p)) { const q = groupOf(s.b, p); q.stones.forEach(i => seen.add(i)); if (q.libs.size === 1) G.atari.push(...q.stones); } }
  for (const c of [1, 2]) { $("p" + c).classList.toggle("on", play && s.turn === c); $("n" + c).textContent = cname(c) + (G.phase === "nigiri" && NG.st !== "show" && NG.st !== "back" ? "" : G.names ? "・" + G.names[c] : G.mode === "ai" ? (c === G.me ? "・你" : "・電腦") : ""); }
  $("playRow").hidden = !play; $("guessRow").hidden = G.phase !== "nigiri"; $("scoreRow").hidden = G.phase !== "score"; $("reviewRow").hidden = G.phase !== "over";
  const mv = G.hist.length - 1; $("bPass").disabled = !canPlay(); $("bEst").disabled = !canPlay() || mv < EST_MIN;
  $("bEst").textContent = mv < EST_MIN ? `形勢 ${mv}/${EST_MIN}` : "形勢判斷"; $("bEst").title = mv < EST_MIN ? `下滿 ${EST_MIN} 手後才能判斷形勢` : ""; $("bUndo").disabled = !canPlay() || G.hist.length < (G.mode === "ai" ? (G.me === 1 ? 3 : 4) : 2);
  $("bResign").disabled = !canPlay();
}
function prompt_() {
  const s = cur(), i = G.hist.length - 1, t = NAMES[Math.min(3, Math.round(Math.min(1, i / 54) * 3))];
  const l = !i ? "" : s.m === null ? `${cname(3 - s.turn)}虛手` : `上一手 ${coord(s.m)}`;
  say(aiTurn() ? "電腦思考中…" : `輪到${cname(s.turn)}`, `第 ${i + 1} 手，${t}${l ? "，" + l : ""}`);
}

function startGame() {
  const f = new FormData($("fNew"));
  Object.assign(G, {mode: f.get("mode"), lv: +f.get("lv"), me: +f.get("col"), phase: "play", names: null, hist: [blank()], dead: new Set(), score: null, busy: false, view: null});
  G.gen++; drops.clear(); ghosts = []; rings = []; est = null; parts = parts.filter(p => p.k !== "petal");
  NG = null; syncLids();
  if (f.get(G.mode === "ai" ? "col" : "tw") === (G.mode === "ai" ? "0" : "guess")) { G.phase = "nigiri"; G.me = 1; nigiri(); return refresh(); }
  refresh(); prompt_(); next();
}

function place(p) {
  const s = cur(), c = s.turn, r = tryMove(s.b, p, c, seenKeys());
  if (!r.ok) { reject(r.why); return false; }
  const caps = s.caps.slice(); caps[c] += r.cap.length;
  G.hist.push({b: r.b, turn: 3 - c, caps, m: p, passes: 0});
  const now = performance.now(), gen = G.gen; est = null; hover = kb ? hover : -1; drops.set(p, now);
  r.cap.forEach((q, i) => ghosts.push({p: q, c: 3 - c, t: now + DROP + i * 55}));
  G.busy = true; refresh(); const old = new Set(G.atari); G.atari = [];
  setTimeout(() => {
    if (gen !== G.gen) return;
    const t = performance.now(), [x, y, rr] = scr(p); Sound.play("stone", c); bump = t + 160; nudge = {p, t};
    rings.push({p, t, d: 520, s: .75, c: c === 1 ? "40,24,6" : "255,250,230"});
    if (!calm) for (let i = 0; i < 12; i++) { const a = rnd(0, 6.3), v = rnd(1, 3.2); parts.push({k: "dust", x: x + Math.cos(a) * rr, y: y + Math.sin(a) * rr, vx: Math.cos(a) * v, vy: Math.sin(a) * v, t, d: rnd(250, 520), s: rnd(.8, 2)}); }
    if (r.cap.length) {                                               /* 提子飛入棋罐 */
      const lr = $("lid" + c).getBoundingClientRect();
      r.cap.forEach((q, i) => {
        const [qx, qy, qr] = scr(q); rings.push({p: q, t: t + i * 55, d: 650, s: 1, c: "200,55,31"});
        if (calm) lidCount[c]++; else flies.push({p: q, i: s.caps[c] + i, x: qx, y: qy, r: qr, c: 3 - c, to: c, tx: lr.left + 12 + Math.min(13, lidCount[c] + i) * 10, ty: lr.top + lr.height / 2, t: t + i * 55});
      }); if (calm) drawLids();
    }
    G.busy = false; refresh();
    if ($("oAtari").checked && G.atari.some(q => !old.has(q) && r.b[q] === 3 - c)) setTimeout(() => Sound.play("atari"), 120);
    prompt_(); next();
  }, DROP);
  return true;
}
function reject(why) { Sound.play("bad"); $("msg").textContent = why; const m = $("msg"); m.classList.remove("shake"); void m.offsetWidth; m.classList.add("shake"); }

function pass() {
  const s = cur(); G.hist.push({b: s.b, turn: 3 - s.turn, caps: s.caps, m: null, passes: s.passes + 1}); est = null;
  Sound.play("pass"); if (cur().passes >= 2) return toScore();
  refresh(); prompt_(); next();
}

/* 電腦落子：分段運算，動畫不會停頓 */
function next() {
  if (G.phase !== "play" || !aiTurn()) return;
  G.busy = true; refresh(); const gen = G.gen, s = cur(), seen = seenKeys(), ok = [];
  for (let p = 0; p < NN; p++) if (tryMove(s.b, p, s.turn, seen).ok) ok.push(p);
  const t0 = performance.now(), n = G.hist.length - 1, budget = [250, 3000, 40000][G.lv], limit = [800, 2200, 5000][G.lv];
  const ai = new Mcts(s.b, s.turn, G.komi, ok, s.m);
  (function slice() {
    if (gen !== G.gen) return; const a = performance.now();
    while (performance.now() - a < 11 && ai.n < budget) ai.step();
    if (ai.n < budget && performance.now() - t0 < limit) return void setTimeout(slice, 0);
    setTimeout(() => {
      if (gen !== G.gen) return; G.busy = false;
      const own = Array.from(ai.own, v => v / ai.n), b = ai.best(), me = s.turn;
      if (!b) return pass();
      const settled = n > 20 && own.every((v, p) => Math.abs(v) > (s.b[p] ? .7 : .82));
      if (settled) return pass();
      if (s.passes) { const r = scoreBoard(s.b, guessDead(s.b, ownership(s.b, me)), G.komi); if (n > 8 && (r.black > r.white) === (me === 1)) return pass(); }
      if (n > 30 && b.wr < .04) return finish(3 - me, `${cname(me)}（電腦）認輸`);
      place(b.p);
    }, Math.max(0, 550 - (performance.now() - t0)));
  })();
}

function toScore() {
  G.phase = "score"; G.dead = guessDead(cur().b, ownership(cur().b, cur().turn, 600)); terrT = performance.now(); rescore(); refresh();
}
function rescore() {
  const r = G.score = scoreBoard(cur().b, G.dead, G.komi);
  say("終局，請點選棋塊標記死子", `黑 ${r.black}，白 ${r.white}（含貼目 ${G.komi}）。已自動判斷，可再修正。`);
}
function finish(w, why, r) {
  G.phase = "over"; G.busy = false; G.view = null; refresh();
  const human = G.mode === "ai"; say(`${cname(w)}勝`, why);
  $("endT").textContent = human ? (w === G.me ? "你贏了！" : "電腦獲勝") : `${cname(w)}獲勝`;
  $("endP").textContent = why;
  $("endTable").innerHTML = r ? `<table><tr><th></th><th>黑方</th><th>白方</th></tr><tr><td>活子</td><td>${r.stones[1]}</td><td>${r.stones[2]}</td></tr><tr><td>圍空</td><td>${r.terr[1]}</td><td>${r.terr[2]}</td></tr><tr><td>貼目</td><td>0</td><td>${G.komi}</td></tr><tr><td>合計</td><td>${r.black}</td><td>${r.white}</td></tr></table>` : "";
  $("rv").max = G.hist.length - 1; $("rv").value = G.hist.length - 1; reviewCount(G.hist.length - 1);
  const good = !human || w === G.me; Sound.play(good ? "win" : "lose"); if (good) petals();
  const gen = G.gen; setTimeout(() => { if (gen === G.gen && G.phase === "over") $("dEnd").showModal(); }, 900);
}
/* 覆盤進度：目前手數／總手數，標籤跟著滑塊移動 */
function reviewCount(i) {
  const n = G.hist.length - 1; $("rvN").textContent = `${i}/${n}`; $("rvN").style.setProperty("--f", n ? i / n : 1); $("rv").setAttribute("aria-valuetext", `第 ${i} 手，共 ${n} 手`);
  $("bPrev").disabled = i <= 0; $("bNext").disabled = i >= n;
}
function review(i) {
  const n = G.hist.length - 1; i = Math.max(0, Math.min(n, i)); const from = G.view ?? n;
  G.view = i === n ? null : i; $("rv").value = i; reviewCount(i); drops.clear(); ghosts = [];
  const h = G.hist[i]; if (i === from + 1 && h.m !== null) { drops.set(h.m, performance.now()); setTimeout(() => Sound.play("stone", 3 - h.turn), DROP); }
  syncLids(); $("sub").textContent = i ? `覆盤：第 ${i} 手，${cname(3 - h.turn)} ${h.m === null ? "虛手" : coord(h.m)}` : "覆盤：開局";
}

/* ---------- 操作 ---------- */
function locate(e) {
  const r = cv.getBoundingClientRect(), k = S / r.width, x = Math.round(((e.clientX - r.left) * k - MG) / CELL), y = Math.round(((e.clientY - r.top) * k - MG) / CELL);
  return x < 0 || y < 0 || x > 8 || y > 8 ? -1 : y * N + x;
}
function act(p) {
  if (p < 0) return;
  if (G.phase === "score") { if (!cur().b[p]) return; const on = !G.dead.has(p); for (const q of groupOf(cur().b, p).stones) on ? G.dead.add(q) : G.dead.delete(q); Sound.play("tick"); rescore(); }
  else if (canPlay()) place(p);
}
cv.addEventListener("pointermove", e => { if (e.pointerType === "mouse") { hover = locate(e); kb = false; } });
cv.addEventListener("pointerleave", () => { if (!kb) hover = -1; });
cv.addEventListener("click", e => { kb = false; hover = -1; act(locate(e)); });
$("wrap").addEventListener("blur", () => { if (kb) { kb = false; hover = -1; } });
$("wrap").addEventListener("keydown", e => {
  const d = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1]}[e.key];
  if (d) { e.preventDefault(); if (hover < 0) hover = 40; else { const x = hover % N + d[0], y = (hover / N | 0) + d[1]; if (x >= 0 && x < 9 && y >= 0 && y < 9) hover = y * N + x; } kb = true; }
  else if ((e.key === "Enter" || e.key === " ") && hover >= 0) { e.preventDefault(); act(hover); }
});
$("bPass").onclick = () => canPlay() && pass();
$("bUndo").onclick = () => {
  if (!canPlay()) return; G.gen++;
  G.hist.pop(); if (G.mode === "ai") while (G.hist.length > 1 && cur().turn !== G.me) G.hist.pop();
  drops.clear(); ghosts = []; est = null; Sound.play("undo"); syncLids(); refresh(); prompt_();
};
/* 形勢判斷：滿 10 手才開放；模擬 4000 盤取平均，同一盤面只算一次，結果固定 */
const EST_MIN = 10, EST_N = 4000, estCache = new Map(); let estJob = 0;
function showEst(o) {
  const d = o.reduce((a, b) => a + b, 0) - G.komi; est = {o, t: performance.now()};
  $("sub").textContent = Math.abs(d) < 2 ? "形勢接近" : `估計${d > 0 ? "黑方" : "白方"}領先約 ${Math.round(Math.abs(d))} 目（已含貼目）`;
}
$("bEst").onclick = () => {
  if (!canPlay() || G.hist.length <= EST_MIN) return;
  const s = cur(), key = keyOf(s.b) + s.turn, job = ++estJob;
  if (estCache.has(key)) return showEst(estCache.get(key));
  const root = new Sim(), sim = new Sim(), own = new Array(NN).fill(0); let n = 0; root.load(s.b);
  $("sub").textContent = "形勢計算中…";
  (function slice() {
    if (job !== estJob || cur() !== s || G.phase !== "play") return; const a = performance.now();
    while (n < EST_N && performance.now() - a < 11) { sim.copy(root); sim.playout(s.turn, 0, 0, null); sim.result(own); n++; }
    if (n < EST_N) return void setTimeout(slice, 0);
    const o = own.map(v => v / n); estCache.set(key, o); showEst(o);
  })();
};
let armed = 0;
$("bResign").onclick = e => {
  if (!canPlay()) return; const b = e.currentTarget;
  if (!armed) { b.textContent = "確定認輸？"; armed = setTimeout(() => { armed = 0; b.textContent = "認輸"; }, 2500); return; }
  clearTimeout(armed); armed = 0; b.textContent = "認輸"; finish(3 - cur().turn, `${cname(cur().turn)}認輸`);
};
$("bConfirm").onclick = () => { const r = G.score, w = r.black > r.white ? 1 : 2; finish(w, `${cname(w)}勝 ${Math.abs(r.black - r.white)} 目`, r); };
$("bResume").onclick = () => { while (G.hist.length > 1 && cur().m === null) G.hist.pop(); if (aiTurn()) { const s = cur(); G.hist.push({b: s.b, turn: 3 - s.turn, caps: s.caps, m: null, passes: 0}); } G.phase = "play"; G.dead = new Set(); G.score = null; refresh(); prompt_(); };
$("bPrev").onclick = () => review(+$("rv").value - 1); $("bNext").onclick = () => review(+$("rv").value + 1); $("rv").oninput = e => review(+e.target.value);
const openNew = () => { $("bCancel").hidden = G.phase === "menu"; $("dNew").showModal(); };
$("bNew").onclick = openNew; $("bAgain").onclick = () => { $("dEnd").close(); openNew(); }; $("bRules").onclick = () => $("dRules").showModal();
$("bCancel").onclick = () => $("dNew").close();
$("dNew").addEventListener("cancel", e => { if (G.phase === "menu") e.preventDefault(); });
$("fNew").addEventListener("change", () => { const f = new FormData($("fNew")), ai = f.get("mode") === "ai"; $("aiOpts").hidden = !ai; $("twoOpts").hidden = ai; $("ngHint").hidden = ai ? f.get("col") !== "0" : f.get("tw") !== "guess"; });
$("fNew").addEventListener("submit", () => { Sound.init(); startGame(); });
$("vMusic").oninput = $("vSfx").oninput = () => Sound.volumes(); $("vSfx").onchange = () => Sound.play("stone", 1);
document.addEventListener("visibilitychange", () => { if (Sound.ctx) document.hidden ? Sound.ctx.suspend() : Sound.ctx.resume(); });
addEventListener("resize", resize);

$("title").textContent = $("dTitle").textContent = STUDENT_ID + " FinalTerm";
resize(); if (document.fonts) document.fonts.ready.then(() => { if (V3.ok) V3.makeTop(); else { S = 0; resize(); } });
if (init3d()) V3.mix = 0; paintMix(); setView("tilt"); for (const b of document.querySelectorAll("[data-view]")) b.onclick = () => setView(b.dataset.view);
refresh(); requestAnimationFrame(frame); openNew();
