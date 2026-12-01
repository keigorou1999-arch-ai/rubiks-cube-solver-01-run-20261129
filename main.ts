// Two-phase Rubik's Cube solver (Kociemba's algorithm), deterministic: the search is bounded by a node count,
// never by the clock. Six views of each cube (three rotations about the URF-DBL axis, each also inverted) are
// searched side by side, sharing one bound, so the shortest solution any of them finds wins.
// Reads /input/<id>/cube.txt, writes /output/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const NODE_BUDGET = 8_000_000; // search nodes per cube
const ENOUGH = 14; // the lowest par (scrambles are 16 to 18 moves, par two under)

// ---------- cubie model ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR. Faces U R F D L B.
type C = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const Z12 = () => Array(12).fill(0);
const BASE: C[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: Z12() },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: Z12() },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: Z12() },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: Z12() },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const solved = (): C => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: Z12() });
function mul(a: C, b: C): C {
  const r = solved();
  for (let i = 0; i < 8; i++) { r.cp[i] = a.cp[b.cp[i]]; r.co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[i] = a.ep[b.ep[i]]; r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return r;
}
function inverse(c: C): C {
  const r = solved();
  for (let i = 0; i < 8; i++) { r.cp[c.cp[i]] = i; r.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[c.ep[i]] = i; r.eo[c.ep[i]] = c.eo[i]; }
  return r;
}
const MOVES: C[] = [];
for (let f = 0; f < 6; f++) { let c = BASE[f]; for (let p = 0; p < 3; p++) { MOVES.push(c); c = mul(c, BASE[f]); } }
const isSolved = (c: C) => c.cp.every((x, i) => x === i) && c.ep.every((x, i) => x === i) && c.co.every((x) => x === 0) && c.eo.every((x) => x === 0);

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
    c.cp[i] = CN.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]); c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]], j = EN.indexOf(a + b);
    if (j >= 0) { c.ep[i] = j; c.eo[i] = 0; } else { c.ep[i] = EN.indexOf(b + a); c.eo[i] = 1; }
  }
  return c;
}
// Whole-cube rotation by 120 degrees about the URF corner: (x, y, z) -> (z, x, y), so U -> F -> R -> U, D -> B -> L -> D.
// Each facelet as its 3D position (centre of the sticker, scaled by 2) plus its outward normal.
function facePos(f: number, r: number, c: number): number[] {
  switch (FACES[f]) {
    case 'U': return [c - 1, 1, r - 1, 0, 1, 0];
    case 'R': return [1, 1 - r, 1 - c, 1, 0, 0];
    case 'F': return [c - 1, 1 - r, 1, 0, 0, 1];
    case 'D': return [c - 1, -1, 1 - r, 0, -1, 0];
    case 'L': return [-1, 1 - r, c - 1, -1, 0, 0];
    default: return [1 - c, 1 - r, -1, 0, 0, -1];
  }
}
const POS = Array.from({ length: 54 }, (_, i) => facePos((i / 9) | 0, ((i % 9) / 3) | 0, i % 3).join());
const ROT_FACET = POS.map((p) => { const [x, y, z, a, b, c] = p.split(',').map(Number); return POS.indexOf([z, x, y, c, a, b].join()); });
const ROT_FACE: Record<string, string> = { U: 'F', F: 'R', R: 'U', D: 'B', B: 'L', L: 'D' };
const UNROT_FACE = [1, 2, 0, 4, 5, 3]; // face index in the rotated frame -> face index in the original frame (U->R, R->F, F->U, ...)
function rotate(s: string): string {
  const out = Array(54);
  for (let i = 0; i < 54; i++) out[ROT_FACET[i]] = ROT_FACE[s[i]];
  return out.join('');
}

// ---------- coordinates and move tables ----------
function permRank(a: ArrayLike<number>, n: number): number {
  let r = 0;
  for (let i = 0; i < n; i++) { let s = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) s++; r = r * (n - i) + s; }
  return r;
}
function permUnrank(r: number, n: number): number[] {
  const d: number[] = [];
  for (let i = n - 1; i >= 0; i--) { d.unshift(r % (n - i)); r = Math.floor(r / (n - i)); }
  const left = Array.from({ length: n }, (_, i) => i), out: number[] = [];
  for (let i = 0; i < n; i++) out.push(left.splice(d[i], 1)[0]);
  return out;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const IS_P2 = ALL.map((m) => P2.includes(m));
// ALLOW[last * 18 + m]: m may follow last (last 18 = none): no same face twice, opposite faces in one order only.
const ALLOW = new Uint8Array(19 * 18);
for (let l = 0; l <= 18; l++) for (let m = 0; m < 18; m++) { const f = (m / 3) | 0, g = (l / 3) | 0; ALLOW[l * 18 + m] = l === 18 || (f !== g && f !== g - 3) ? 1 : 0; }

const twistOf = (c: C) => { let r = 0; for (let i = 0; i < 7; i++) r = r * 3 + c.co[i]; return r; };
const flipOf = (c: C) => { let r = 0; for (let i = 0; i < 11; i++) r = r * 2 + c.eo[i]; return r; };
// Positions of four given edges as a base-12 4-tuple (20736 values).
const tupleOf = (c: C, first: number) => { const p = [0, 0, 0, 0]; for (let i = 0; i < 12; i++) { const e = c.ep[i] - first; if (e >= 0 && e < 4) p[e] = i; } return ((p[0] * 12 + p[1]) * 12 + p[2]) * 12 + p[3]; };

function table(n: number, moves: number[], dec: (i: number) => C, enc: (c: C) => number): Uint16Array {
  const t = new Uint16Array(n * moves.length);
  for (let i = 0; i < n; i++) { const c = dec(i); for (let k = 0; k < moves.length; k++) t[i * moves.length + k] = enc(mul(c, MOVES[moves[k]])); }
  return t;
}
const TW = table(2187, ALL, (i) => { const c = solved(); let s = 0; for (let k = 6; k >= 0; k--) { c.co[k] = i % 3; s += c.co[k]; i = (i / 3) | 0; } c.co[7] = (15 - s) % 3; return c; }, twistOf);
const FL = table(2048, ALL, (i) => { const c = solved(); let s = 0; for (let k = 10; k >= 0; k--) { c.eo[k] = i & 1; s += c.eo[k]; i >>= 1; } c.eo[11] = s & 1; return c; }, flipOf);
const CPF = table(40320, ALL, (i) => { const c = solved(); c.cp = permUnrank(i, 8); return c; }, (c) => permRank(c.cp, 8));
// Edge tuple table: the edge at position MOVES[m].ep[i] goes to position i.
const DEST = ALL.map((m) => { const d = Z12(); MOVES[m].ep.forEach((from, to) => { d[from] = to; }); return d; });
const ET = new Uint16Array(20736 * 18);
for (let t = 0; t < 20736; t++) {
  const p = [(t / 1728) | 0, ((t / 144) | 0) % 12, ((t / 12) | 0) % 12, t % 12];
  for (let m = 0; m < 18; m++) { const d = DEST[m]; ET[t * 18 + m] = ((d[p[0]] * 12 + d[p[1]]) * 12 + d[p[2]]) * 12 + d[p[3]]; }
}
// Slice tuple -> the combination of its four positions (0..494) and, when all are in the slice, its permutation (0..23).
const MASK2IDX = new Int16Array(4096).fill(-1);
{ let n = 0; for (let m = 0; m < 4096; m++) { let b = 0; for (let k = m; k; k &= k - 1) b++; if (b === 4) MASK2IDX[m] = n++; } }
const T2SL = new Int16Array(20736), T2SS = new Int8Array(20736).fill(-1);
for (let t = 0; t < 20736; t++) {
  const p = [(t / 1728) | 0, ((t / 144) | 0) % 12, ((t / 12) | 0) % 12, t % 12];
  T2SL[t] = MASK2IDX[(1 << p[0]) | (1 << p[1]) | (1 << p[2]) | (1 << p[3])];
  if (p.every((x) => x >= 8)) { const e = [0, 0, 0, 0]; p.forEach((pos, k) => { e[pos - 8] = k; }); T2SS[t] = permRank(e, 4); }
}
// Phase-1 move table on the slice combination, for the pruning tables.
const SL = new Uint16Array(495 * 18);
{ const seen = new Uint8Array(495); for (let t = 0; t < 20736; t++) { const s = T2SL[t]; if (s < 0 || seen[s]) continue; seen[s] = 1; for (let m = 0; m < 18; m++) SL[s * 18 + m] = T2SL[ET[t * 18 + m]]; } }
const CP = table(40320, P2, (i) => { const c = solved(); c.cp = permUnrank(i, 8); return c; }, (c) => permRank(c.cp, 8));
const EP = table(40320, P2, (i) => { const c = solved(); c.ep = permUnrank(i, 8).concat([8, 9, 10, 11]); return c; }, (c) => permRank(c.ep, 8));
const SS = table(24, P2, (i) => { const c = solved(); c.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permUnrank(i, 4).map((x) => x + 8)); return c; }, (c) => permRank(c.ep.slice(8).map((x) => x - 8), 4));

function prune(n1: number, n2: number, nm: number, t1: Uint16Array, t2: Uint16Array, start: number): Int8Array {
  const d = new Int8Array(n1 * n2).fill(-1), q = new Int32Array(n1 * n2);
  let h = 0, tl = 0;
  d[start] = 0; q[tl++] = start;
  while (h < tl) {
    const x = q[h++], a = (x / n2) | 0, b = x % n2, nd = d[x] + 1;
    for (let k = 0; k < nm; k++) { const y = t1[a * nm + k] * n2 + t2[b * nm + k]; if (d[y] < 0) { d[y] = nd; q[tl++] = y; } }
  }
  return d;
}
const SOLVED_SL = T2SL[tupleOf(solved(), 8)];
const PTS = prune(2187, 495, 18, TW, SL, SOLVED_SL);
const PFS = prune(2048, 495, 18, FL, SL, SOLVED_SL);
const PTF = prune(2187, 2048, 18, TW, FL, 0);
const PCS = prune(40320, 24, 10, CP, SS, 0);
const PES = prune(40320, 24, 10, EP, SS, 0);
// ---------- symmetry-reduced phase-1 table ----------
// The 8 rotations that keep the U-D axis (a quarter turns about U-D, then b half turns about F-B) act on the phase-1
// coordinates. flip x slice falls into classes under them; a state is (class, twist seen through the class's
// symmetry). Each entry keeps 2 bits: 0 = phase-1 distance <= PD - 2, 1 = PD - 1, 2 = PD, 3 = more than PD.
const PD = 8;
const rotY = (v: number[]) => [v[2], v[1], -v[0], v[5], v[4], -v[3]];
const rotZ2 = (v: number[]) => [-v[0], -v[1], v[2], -v[3], -v[4], v[5]];
const SYM_FACET: number[][] = [];
for (let b = 0; b < 2; b++) for (let a = 0; a < 4; a++) {
  SYM_FACET.push(POS.map((p) => { let v = p.split(',').map(Number); for (let i = 0; i < a; i++) v = rotY(v); if (b) v = rotZ2(v); return POS.indexOf(v.join()); }));
}
const NSYM = 8;
// Per symmetry: where each corner / edge position goes, and whether an edge's reference facelet changes side.
const SYM_C = SYM_FACET.map((fp) => CF.map((f) => CF.findIndex((g) => g[0] === fp[f[0]])));
const SYM_E = SYM_FACET.map((fp) => EF.map((f) => EF.findIndex((g) => g.includes(fp[f[0]]))));
const SYM_EF = SYM_FACET.map((fp, k) => EF.map((f, i) => (EF[SYM_E[k][i]][0] === fp[f[0]] ? 0 : 1)));
const SYM_INV = SYM_FACET.map((fp) => SYM_FACET.findIndex((gp) => fp.every((x, i) => gp[x] === i)));
// Bits of a 12-bit edge word (bit 11 - i for position i) moved by symmetry k.
const PB = SYM_E.map((pe) => { const t = new Uint16Array(4096); for (let v = 0; v < 4096; v++) { let r = 0; for (let i = 0; i < 12; i++) if (v >> (11 - i) & 1) r |= 1 << (11 - pe[i]); t[v] = r; } return t; });
const IDX2MASK = new Uint16Array(495);
for (let m = 0; m < 4096; m++) if (MASK2IDX[m] >= 0) IDX2MASK[MASK2IDX[m]] = m;
// Slice mask as a 12-bit word (bit 11 - i): positions holding slice edges.
const SLW = new Uint16Array(495);
for (let s = 0; s < 495; s++) { let r = 0; for (let i = 0; i < 12; i++) if (IDX2MASK[s] >> i & 1) r |= 1 << (11 - i); SLW[s] = r; }
const WORD2SL = new Int16Array(4096).fill(-1);
for (let s = 0; s < 495; s++) WORD2SL[SLW[s]] = s;
// Conjugate flip x slice by symmetry k: an edge's new orientation is its old one, flipped by its position's flag and
// by its own (home position's) flag; the home flag is the same for all U-D edges and for all slice edges.
const SYM_XC = SYM_EF.map((f, k) => { let r = 0; for (let i = 0; i < 12; i++) if (f[i] ^ f[0]) r |= 1 << (11 - SYM_E[k][i]); return r; });
const SYM_SF = SYM_EF.map((f) => f[8] ^ f[0]);
function conjFS(k: number, flip: number, sl: number): number {
  let par = 0; for (let x = flip; x; x &= x - 1) par ^= 1;
  const w = PB[k][(flip << 1) | par] ^ SYM_XC[k] ^ (SYM_SF[k] ? PB[k][SLW[sl]] : 0);
  return (w >> 1) * 495 + WORD2SL[PB[k][SLW[sl]]];
}
// Twist conjugated by symmetry k: orientations move with their positions.
const TC = new Uint16Array(NSYM * 2187);
for (let k = 0; k < NSYM; k++) for (let t = 0; t < 2187; t++) {
  const co = Array(8).fill(0); let x = t, s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; }
  co[7] = (15 - s) % 3;
  const nc = Array(8).fill(0); for (let i = 0; i < 8; i++) nc[SYM_C[k][i]] = co[i];
  let r = 0; for (let i = 0; i < 7; i++) r = r * 3 + nc[i]; TC[k * 2187 + t] = r;
}
// Classes of flip x slice: FS_CLS[raw] = class * 8 + the symmetry taking raw to its class's representative.
const FS_CLS = new Uint32Array(2048 * 495).fill(0xffffffff);
const FS_REP: number[] = [], FS_STAB: number[] = [];
for (let r = 0; r < 2048 * 495; r++) {
  if (FS_CLS[r] !== 0xffffffff) continue;
  const c = FS_REP.length; FS_REP.push(r); let stab = 0;
  for (let k = 0; k < NSYM; k++) {
    const r2 = conjFS(k, (r / 495) | 0, r % 495);
    if (r2 === r) stab |= 1 << k;
    if (FS_CLS[r2] === 0xffffffff) FS_CLS[r2] = c * NSYM + SYM_INV[k];
  }
  FS_STAB.push(stab);
}
const NCLS = FS_REP.length;
const P1T = new Uint8Array(Math.ceil((NCLS * 2187) / 4)).fill(0xff);
const p1get = (i: number) => (P1T[i >> 2] >> ((i & 3) << 1)) & 3;
const p1idx = (flip: number, sl: number, tw: number) => { const cs = FS_CLS[flip * 495 + sl]; return (cs >>> 3) * 2187 + TC[(cs & 7) * 2187 + tw]; };
{
  const mark = (i: number, d: number) => { const sh = (i & 3) << 1, code = d <= PD - 2 ? 0 : d - PD + 2; P1T[i >> 2] = (P1T[i >> 2] & ~(3 << sh)) | (code << sh); };
  let front = new Int32Array([p1idx(0, SOLVED_SL, 0)]);
  mark(front[0], 0);
  const buf = new Int32Array(4_000_000);
  for (let d = 1; d <= PD; d++) {
    let n = 0;
    for (const i of front) {
      const c = (i / 2187) | 0, tw = i % 2187, rep = FS_REP[c], flip = (rep / 495) | 0, sl = rep % 495;
      for (let m = 0; m < 18; m++) {
        const cs = FS_CLS[FL[flip * 18 + m] * 495 + SL[sl * 18 + m]], c2 = cs >>> 3, t2 = TC[(cs & 7) * 2187 + TW[tw * 18 + m]];
        const j = c2 * 2187 + t2;
        if (p1get(j) !== 3) continue;
        mark(j, d);
        if (d < PD) buf[n++] = j;
        const st = FS_STAB[c2];
        if (st > 1) for (let k = 1; k < NSYM; k++) if (st >> k & 1) { const j2 = c2 * 2187 + TC[k * 2187 + t2]; if (p1get(j2) === 3) mark(j2, d); }
      }
    }
    front = buf.slice(0, n);
  }
}

// ---------- search ----------
const NAMES = ALL.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]);
type View = { tw: number; fl: number; st: number; cp: number; ut: number; dt: number; rot: number; inv: boolean };

function solve(facelets: string, budget: number): { sol: number[]; used: number } {
  const views: View[] = [];
  let s = facelets;
  for (let rot = 0; rot < 3; rot++, s = rotate(s)) {
    for (const inv of [false, true]) {
      const c = inv ? inverse(parse(s)) : parse(s);
      views.push({ tw: twistOf(c), fl: flipOf(c), st: tupleOf(c, 8), cp: permRank(c.cp, 8), ut: tupleOf(c, 0), dt: tupleOf(c, 4), rot, inv });
    }
  }
  let best: number[] = [], bestView: View = views[0], bestLen = 31, nodes = 0;
  const p1 = new Int32Array(32), p2 = new Int32Array(32);
  let v: View = views[0], d1 = 0;
  const edges = new Int32Array(8);

  function phase2(cp: number, ep: number, ss: number, left: number, last: number, depth: number): boolean {
    nodes++;
    if (left === 0) return cp === 0 && ep === 0 && ss === 0;
    for (let k = 0; k < 10; k++) {
      const m = P2[k];
      if (!ALLOW[last * 18 + m]) continue;
      const c2 = CP[cp * 10 + k], e2 = EP[ep * 10 + k], s2 = SS[ss * 10 + k];
      if (PCS[c2 * 24 + s2] >= left || PES[e2 * 24 + s2] >= left) continue;
      p2[depth] = m;
      if (phase2(c2, e2, s2, left - 1, m, depth + 1)) return true;
    }
    return false;
  }

  function leaf(st: number, cp: number): void {
    let ut = v.ut, dt = v.dt;
    for (let i = 0; i < d1; i++) { const m = p1[i]; ut = ET[ut * 18 + m]; dt = ET[dt * 18 + m]; }
    for (let k = 3; k >= 0; k--) { edges[ut % 12] = k; ut = (ut / 12) | 0; edges[dt % 12] = k + 4; dt = (dt / 12) | 0; }
    const ep = permRank(edges, 8), ss = T2SS[st];
    const h = Math.max(PCS[cp * 24 + ss], PES[ep * 24 + ss]);
    const last = d1 ? p1[d1 - 1] : 18;
    for (let d = h; d1 + d < bestLen; d++) {
      if (phase2(cp, ep, ss, d, last, 0)) {
        best = Array.from(p1.subarray(0, d1)).concat(Array.from(p2.subarray(0, d)));
        bestLen = best.length; bestView = v;
        if (bestLen <= ENOUGH) budget = nodes; // par is never below ENOUGH: nothing shorter scores more
        return;
      }
    }
  }

  function phase1(tw: number, fl: number, st: number, cp: number, left: number, last: number, depth: number): void {
    nodes++;
    if (left === 0) { if (last === 18 || !IS_P2[last]) leaf(st, cp); return; }
    for (let m = 0; m < 18; m++) {
      if (!ALLOW[last * 18 + m]) continue;
      const t2 = TW[tw * 18 + m], f2 = FL[fl * 18 + m], s2 = ET[st * 18 + m], sl = T2SL[s2];
      if (PTS[t2 * 495 + sl] >= left || PFS[f2 * 495 + sl] >= left || PTF[t2 * 2048 + f2] >= left) continue;
      if (left <= PD + 1) { const code = p1get(p1idx(f2, sl, t2)); if (code && code + PD - 2 >= left) continue; }
      const c2 = CPF[cp * 18 + m];
      p1[depth] = m;
      phase1(t2, f2, s2, c2, left - 1, m, depth + 1);
      if (nodes >= budget || d1 >= bestLen) return;
    }
  }

  // Every solution of length < bestLen is found by trying each phase-1 length d1 < bestLen in each view.
  for (d1 = 0; d1 < bestLen && nodes < budget; d1++) {
    for (v of views) {
      const sl = T2SL[v.st];
      if (Math.max(PTS[v.tw * 495 + sl], PFS[v.fl * 495 + sl], PTF[v.tw * 2048 + v.fl]) > d1) continue;
      phase1(v.tw, v.fl, v.st, v.cp, d1, 18, 0);
      if (nodes >= budget || d1 >= bestLen) break;
    }
  }
  // Back to the original frame: undo the inversion, then the rotation.
  let sol = best;
  if (bestView.inv) sol = sol.slice().reverse().map((m) => m - (m % 3) + 2 - (m % 3));
  for (let r = 0; r < bestView.rot; r++) sol = sol.map((m) => UNROT_FACE[(m / 3) | 0] * 3 + (m % 3));
  return { sol, used: nodes };
}

// One node budget for the whole set: what a cube leaves unused passes to the next one.
let spare = 0;
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const { sol, used } = solve(facelets, NODE_BUDGET + spare);
  spare = Math.max(0, NODE_BUDGET + spare - used);
  let c = parse(facelets);
  for (const m of sol) c = mul(c, MOVES[m]);
  if (!isSolved(c)) process.stderr.write(`${id}: solution does not solve the cube\n`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => NAMES[m]).join(' ') + '\n');
}
