// Two-phase Rubik's Cube solver (Kociemba's algorithm), deterministic: the search is bounded by a node count,
// never by the clock. Reads /input/<id>/cube.txt, writes /output/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const NODE_BUDGET = 6_000_000; // search nodes per cube

// ---------- cubie model ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR. Faces U R F D L B.
type C = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const BASE: C[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: Array(12).fill(0) },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: Array(12).fill(0) },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: Array(12).fill(0) },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const solved = (): C => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) });
function mul(a: C, b: C): C {
  const r = solved();
  for (let i = 0; i < 8; i++) { r.cp[i] = a.cp[b.cp[i]]; r.co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[i] = a.ep[b.ep[i]]; r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return r;
}
const MOVES: C[] = [];
for (let f = 0; f < 6; f++) { let c = BASE[f]; for (let p = 0; p < 3; p++) { MOVES.push(c); c = mul(c, BASE[f]); } }

// ---------- facelets ----------
const FACES = 'URFDLB';
const fl = (s: string) => s.split(' ').map((t) => 9 * FACES.indexOf(t[0]) + +t[1] - 1);
const CF = ['U9 R1 F3', 'U7 F1 L3', 'U1 L1 B3', 'U3 B1 R3', 'D3 F9 R7', 'D1 L9 F7', 'D7 B9 L7', 'D9 R9 B7'].map(fl);
const EF = ['U6 R2', 'U8 F2', 'U4 L2', 'U2 B2', 'D6 R8', 'D2 F8', 'D4 L8', 'D8 B8', 'F6 R4', 'F4 L6', 'B6 L4', 'B4 R6'].map(fl);
const CN = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EN = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parse(s: string): C {
  const c = solved();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    const name = s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]];
    c.cp[i] = CN.indexOf(name); c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EN.indexOf(a + b);
    if (j >= 0) { c.ep[i] = j; c.eo[i] = 0; } else { c.ep[i] = EN.indexOf(b + a); c.eo[i] = 1; }
  }
  return c;
}

// ---------- coordinates ----------
function permRank(a: number[]): number {
  let r = 0;
  for (let i = 0; i < a.length; i++) { let s = 0; for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) s++; r = r * (a.length - i) + s; }
  return r;
}
function permUnrank(r: number, n: number): number[] {
  const d: number[] = [];
  for (let i = n - 1; i >= 0; i--) { d.unshift(r % (n - i)); r = Math.floor(r / (n - i)); }
  const left = Array.from({ length: n }, (_, i) => i), out: number[] = [];
  for (let i = 0; i < n; i++) out.push(left.splice(d[i], 1)[0]);
  return out;
}
const MASK2IDX = new Int16Array(4096).fill(-1), IDX2MASK: number[] = [];
for (let m = 0; m < 4096; m++) { let b = 0; for (let k = m; k; k &= k - 1) b++; if (b === 4) { MASK2IDX[m] = IDX2MASK.length; IDX2MASK.push(m); } }
const twistOf = (c: C) => { let r = 0; for (let i = 0; i < 7; i++) r = r * 3 + c.co[i]; return r; };
const flipOf = (c: C) => { let r = 0; for (let i = 0; i < 11; i++) r = r * 2 + c.eo[i]; return r; };
const sliceOf = (c: C) => { let m = 0; for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) m |= 1 << i; return MASK2IDX[m]; };
const cpOf = (c: C) => permRank(c.cp);
const epOf = (c: C) => permRank(c.ep.slice(0, 8));
const ssOf = (c: C) => permRank(c.ep.slice(8).map((x) => x - 8));

// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

function table(n: number, moves: number[], dec: (i: number) => C, enc: (c: C) => number): Int32Array {
  const t = new Int32Array(n * moves.length);
  for (let i = 0; i < n; i++) { const c = dec(i); for (let k = 0; k < moves.length; k++) t[i * moves.length + k] = enc(mul(c, MOVES[moves[k]])); }
  return t;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
const TW = table(2187, ALL, (i) => { const c = solved(); let s = 0; for (let k = 6; k >= 0; k--) { c.co[k] = i % 3; s += c.co[k]; i = (i / 3) | 0; } c.co[7] = (15 - s) % 3; return c; }, twistOf);
const FL = table(2048, ALL, (i) => { const c = solved(); let s = 0; for (let k = 10; k >= 0; k--) { c.eo[k] = i & 1; s += c.eo[k]; i >>= 1; } c.eo[11] = s & 1; return c; }, flipOf);
const SL = table(495, ALL, (i) => { const c = solved(); const m = IDX2MASK[i]; let a = 8, b = 0; for (let k = 0; k < 12; k++) c.ep[k] = m >> k & 1 ? a++ : b++; return c; }, sliceOf);
const CP = table(40320, P2, (i) => { const c = solved(); c.cp = permUnrank(i, 8); return c; }, cpOf);
const EP = table(40320, P2, (i) => { const c = solved(); c.ep = permUnrank(i, 8).concat([8, 9, 10, 11]); return c; }, epOf);
const SS = table(24, P2, (i) => { const c = solved(); c.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permUnrank(i, 4).map((x) => x + 8)); return c; }, ssOf);

function prune(n1: number, n2: number, nm: number, t1: Int32Array, t2: Int32Array, start: number): Int8Array {
  const d = new Int8Array(n1 * n2).fill(-1), q = new Int32Array(n1 * n2);
  let h = 0, tl = 0;
  d[start] = 0; q[tl++] = start;
  while (h < tl) {
    const x = q[h++], a = (x / n2) | 0, b = x % n2, nd = d[x] + 1;
    for (let k = 0; k < nm; k++) { const y = t1[a * nm + k] * n2 + t2[b * nm + k]; if (d[y] < 0) { d[y] = nd; q[tl++] = y; } }
  }
  return d;
}
const SOLVED_SLICE = sliceOf(solved());
const PTS = prune(2187, 495, 18, TW, SL, SOLVED_SLICE);
const PFS = prune(2048, 495, 18, FL, SL, SOLVED_SLICE);
const PCS = prune(40320, 24, 10, CP, SS, 0);
const PES = prune(40320, 24, 10, EP, SS, 0);

// ---------- search ----------
const NAMES = ALL.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]);
const allowed = (m: number, last: number) => { if (last < 0) return true; const f = (m / 3) | 0, g = (last / 3) | 0; return f !== g && f !== g - 3; };

function solve(cube: C): number[] {
  let best: number[] | null = null, bestLen = 31, nodes = 0;
  const p1: number[] = [], p2: number[] = [];

  function phase2(cp: number, ep: number, ss: number, left: number, last: number): boolean {
    nodes++;
    if (left === 0) return cp === 0 && ep === 0 && ss === 0;
    for (let k = 0; k < 10; k++) {
      const m = P2[k];
      if (!allowed(m, last)) continue;
      const c2 = CP[cp * 10 + k], e2 = EP[ep * 10 + k], s2 = SS[ss * 10 + k];
      if (PCS[c2 * 24 + s2] >= left || PES[e2 * 24 + s2] >= left) continue;
      p2.push(m);
      if (phase2(c2, e2, s2, left - 1, m)) return true;
      p2.pop();
    }
    return false;
  }

  function leaf(): void {
    let c = cube;
    for (const m of p1) c = mul(c, MOVES[m]);
    const cp = cpOf(c), ep = epOf(c), ss = ssOf(c);
    const h = Math.max(PCS[cp * 24 + ss], PES[ep * 24 + ss]);
    const last = p1.length ? p1[p1.length - 1] : -1;
    for (let d = h; p1.length + d < bestLen; d++) {
      p2.length = 0;
      if (phase2(cp, ep, ss, d, last)) { best = p1.concat(p2); bestLen = best.length; return; }
    }
  }

  function phase1(tw: number, fl: number, sl: number, left: number, last: number): void {
    if (nodes > NODE_BUDGET) return;
    nodes++;
    if (left === 0) {
      if (last < 0 || !P2.includes(last)) leaf();
      return;
    }
    for (let m = 0; m < 18; m++) {
      if (!allowed(m, last)) continue;
      const t2 = TW[tw * 18 + m], f2 = FL[fl * 18 + m], s2 = SL[sl * 18 + m];
      const h = Math.max(PTS[t2 * 495 + s2], PFS[f2 * 495 + s2]);
      if (h >= left) continue;
      p1.push(m);
      phase1(t2, f2, s2, left - 1, m);
      p1.pop();
      if (nodes > NODE_BUDGET) return;
    }
  }

  const tw = twistOf(cube), fl = flipOf(cube), sl = sliceOf(cube);
  for (let d1 = Math.max(PTS[tw * 495 + sl], PFS[fl * 495 + sl]); d1 < bestLen && nodes <= NODE_BUDGET; d1++) phase1(tw, fl, sl, d1, -1);
  return best ?? [];
}

for (const id of readdirSync(I).sort()) {
  const cube = parse(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const sol = solve(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => NAMES[m]).join(' ') + '\n');
}
