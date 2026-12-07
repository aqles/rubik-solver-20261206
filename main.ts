// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
//
// Two-phase (Kociemba) solver written from scratch, heavily optimised for
// short solutions within a fixed deterministic node budget: no wall clock,
// no randomness, so two runs on the same set are byte-identical.
//
// Phase 1 drives the cube into <U,D,R2,F2,L2,B2> tracked by twist (3^7),
// flip (2^11) and slice (C(12,4)) coordinates with three pair pruning
// tables. Phase 2 finishes inside the subgroup tracked by corner perm
// (8!), UD-edge perm (8!) and middle-edge perm (4!) with two pair pruning
// tables. The search enumerates phase-1 endpoints level by level, caps the
// phase-2 work spent on any single endpoint and the nodes spent per
// phase-1 level, and keeps the shortest solution found. Several passes
// over the set (different cube orientations / inverse) spend the remaining
// budget where solutions are longest.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);

// Corner cubies: 0 URF, 1 UFL, 2 ULB, 3 UBR, 4 DFR, 5 DLF, 6 DBL, 7 DRB.
// Edge cubies: 0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF, 6 DL, 7 DB, 8 FR, 9 FL, 10 BL, 11 BR.
// Composition: new[slot] = old[perm[slot]], orientation += delta[slot].
const FACE_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const FACE_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const FACE_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const FACE_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function solvedState() {
  return { cp: [0,1,2,3,4,5,6,7], co: [0,0,0,0,0,0,0,0],
           ep: [0,1,2,3,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] };
}
const _tcp = new Array(8), _tco = new Array(8), _tep = new Array(12), _teo = new Array(12);
function turnFace(s, face) {
  const cp = FACE_CP[face], co = FACE_CO[face], ep = FACE_EP[face], eo = FACE_EO[face];
  for (let i = 0; i < 8; i++) { _tcp[i] = s.cp[cp[i]]; _tco[i] = s.co[cp[i]] + co[i]; if (_tco[i] >= 3) _tco[i] -= 3; }
  for (let i = 0; i < 12; i++) { _tep[i] = s.ep[ep[i]]; _teo[i] = s.eo[ep[i]] ^ eo[i]; }
  for (let i = 0; i < 8; i++) { s.cp[i] = _tcp[i]; s.co[i] = _tco[i]; }
  for (let i = 0; i < 12; i++) { s.ep[i] = _tep[i]; s.eo[i] = _teo[i]; }
}
function applyMove(s, m) {
  const face = (m / 3) | 0, times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(s, face);
}
function toFacelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + s.co[i]) % 3]] = CORNER_COLOR[s.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + s.eo[i]) % 2]] = EDGE_COLOR[s.ep[i]][n];
  return out.join('');
}
function fromFacelets(str) {
  if (typeof str !== 'string' || !/^[URFDLB]{54}$/.test(str)) return null;
  for (let i = 0; i < 6; i++) if (str[9 * i + 4] !== FACES[i]) return null;
  const s = solvedState();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && str[CORNER_FACELET[i][ori]] !== 'U' && str[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = str[CORNER_FACELET[i][ori]], b = str[CORNER_FACELET[i][(ori + 1) % 3]], c = str[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === c);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); s.cp[i] = j; s.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = str[EDGE_FACELET[i][0]], b = str[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); s.ep[i] = j; s.eo[i] = o;
  }
  if (toFacelets(s) !== str) return null;
  return s;
}
// Inverse cubie state: applying its solution (reversed, inverted) solves s.
function inverseState(s) {
  const r = solvedState();
  for (let i = 0; i < 8; i++) { r.cp[s.cp[i]] = i; r.co[s.cp[i]] = (3 - s.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[s.ep[i]] = i; r.eo[s.ep[i]] = s.eo[i]; }
  return r;
}


// ---------------------------------------------------------- cube rotations
// Rotating the whole cube so a different axis becomes the UD axis gives a
// different two-phase search landscape with the same optimum. Facelet
// geometry: per face, normal / right (col+) / down (row+) vectors.
const FACE_BASIS = [
  [[0,1,0],[1,0,0],[0,0,1]], [[1,0,0],[0,0,-1],[0,-1,0]],
  [[0,0,1],[1,0,0],[0,-1,0]], [[0,-1,0],[1,0,0],[0,0,-1]],
  [[-1,0,0],[0,0,1],[0,-1,0]], [[0,0,-1],[-1,0,0],[0,-1,0]],
];
// All 48 symmetries of the cube (24 rotations, 24 reflections), identity
// first, then the two other axis choices, then the rest. A reflection
// reverses quarter-turn direction, handled in unrotateMoves.
function allSymmetries() {
  const perms = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const parity = (p) => (p[0] - p[1]) * (p[0] - p[2]) * (p[1] - p[2]) > 0 ? -1 : 1;
  const fns = [];
  for (const p of perms) for (let s = 0; s < 8; s++) {
    const signs = [s & 1 ? -1 : 1, s & 2 ? -1 : 1, s & 4 ? -1 : 1];
    const det = parity(p) * signs[0] * signs[1] * signs[2];
    fns.push({ fn: (v) => [signs[0] * v[p[0]], signs[1] * v[p[1]], signs[2] * v[p[2]]], mirror: det < 0 });
  }
  // identity first, then axis variants (R up, B up), rotations before reflections
  const rank = (e, i) => (i === 0 ? 0 : e.mirror ? 3 : 1);
  return fns.map((e, i) => [rank(e, i), i, e]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map((x) => x[2]);
}
const ROT_FNS = allSymmetries();
const ROTATIONS = ROT_FNS.map(({ fn: R, mirror }) => {
  const geom = [];
  const byKey = new Map();
  for (let i = 0; i < 54; i++) {
    const f = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3;
    const [n, right, down] = FACE_BASIS[f];
    const pos = [0, 1, 2].map((k) => n[k] + right[k] * (c - 1) + down[k] * (r - 1));
    geom.push({ pos, normal: n });
    byKey.set(pos.join(',') + '|' + n.join(','), i);
  }
  const perm = new Array(54);
  for (let j = 0; j < 54; j++) {
    const g = geom[j];
    perm[byKey.get(R(g.pos).join(',') + '|' + R(g.normal).join(','))] = j;
  }
  const relabel = {};
  for (let f = 0; f < 6; f++) relabel[FACES[(perm[9 * f + 4] / 9) | 0]] = FACES[f];
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) {
    const rn = R(FACE_BASIS[f][0]).join(',');
    faceMap[FACE_BASIS.findIndex((b) => b[0].join(',') === rn)] = f;
  }
  return { perm, relabel, faceMap, mirror };
});
function rotateCube(cube, ri) {
  const str = toFacelets(cube);
  const { perm, relabel } = ROTATIONS[ri];
  let out = '';
  for (let i = 0; i < 54; i++) out += relabel[str[perm[i]]];
  return fromFacelets(out);
}
function unrotateMoves(moves, ri) {
  const { faceMap, mirror } = ROTATIONS[ri];
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (mirror ? [2, 1, 0][m % 3] : m % 3));
}

// ---------------------------------------------------------------- coordinates
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CP = 40320, N_UDEP = 40320, N_MEP = 24;
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return s;
}
function twistOf(s) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + s.co[i]; return v; }
function setTwist(s, t) {
  let p = 0;
  for (let i = 6; i >= 0; i--) { s.co[i] = t % 3; p += s.co[i]; t = (t / 3) | 0; }
  s.co[7] = (3 - (p % 3)) % 3;
}
function flipOf(s) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + s.eo[i]; return v; }
function setFlip(s, f) {
  let p = 0;
  for (let i = 10; i >= 0; i--) { s.eo[i] = f % 2; p += s.eo[i]; f = (f / 2) | 0; }
  s.eo[11] = p % 2;
}
function sliceOf(s) {
  let idx = 0, k = 0;
  for (let slot = 0; slot < 12; slot++) if (s.ep[slot] >= 8) { idx += cnk(slot, k + 1); k++; }
  return N_SLICE - 1 - idx;
}
function setSlice(s, idx) {
  idx = N_SLICE - 1 - idx;
  const q = [0, 0, 0, 0];
  let rest = idx;
  for (let k = 3; k >= 0; k--) {
    let n = k;
    while (cnk(n + 1, k + 1) <= rest) n++;
    q[k] = n; rest -= cnk(n, k + 1);
  }
  let mi = 0, ui = 0;
  for (let slot = 0; slot < 12; slot++) {
    if (mi < 4 && q[mi] === slot) { s.ep[slot] = 8 + mi; mi++; } else { s.ep[slot] = ui; ui++; }
  }
}
function permIndex(p, n, off) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[off + j] < p[off + i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function setPerm(p, idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i], d = (idx / f) | 0;
    idx -= d * f; p[i] = avail.splice(d, 1)[0];
  }
}
function cpOf(s) { return permIndex(s.cp, 8, 0); }
function setCp(s, idx) { setPerm(s.cp, idx, 8); }
function udepOf(s) { return permIndex(s.ep, 8, 0); }
function setUdep(s, idx) {
  const p = new Array(8); setPerm(p, idx, 8);
  for (let i = 0; i < 8; i++) s.ep[i] = p[i];
  for (let i = 8; i < 12; i++) s.ep[i] = i;
}
function mepOf(s) {
  // values 8..11; permIndex comparisons work unchanged
  return permIndex(s.ep, 4, 8);
}
function setMep(s, idx) {
  const p = new Array(4); setPerm(p, idx, 4);
  for (let i = 0; i < 4; i++) s.ep[8 + i] = p[i] + 8;
  for (let i = 0; i < 8; i++) s.ep[i] = i;
}

// ---------------------------------------------------------------- tables
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const MOVE2_INDEX = new Int8Array(18).fill(-1);
for (let j = 0; j < 10; j++) MOVE2_INDEX[MOVES2[j]] = j;
const IS_MOVE2 = new Uint8Array(18);
for (const m of MOVES2) IS_MOVE2[m] = 1;
const ALL18 = Array.from({ length: 18 }, (_, m) => m);

// Edge permutation of each of the 18 moves (for tracking ep along phase 1).
const EP_MOVE = [], CP_MOVE = [];
for (let m = 0; m < 18; m++) {
  const s = solvedState(); applyMove(s, m);
  EP_MOVE.push(Int8Array.from(s.ep));
  CP_MOVE.push(Int8Array.from(s.cp));
}
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function permIndexFast(p, n) {
  let idx = 0, mask = 0;
  for (let i = 0; i < n; i++) {
    const v = p[i];
    idx += POP8[((1 << v) - 1) & ~mask] * FACT[n - 1 - i];
    mask |= 1 << v;
  }
  return idx;
}
// Move table for a permutation coordinate: decode each perm once, apply
// each move's permutation, re-encode.
function buildPermTable(size, n, movePerms) {
  const table = new Int32Array(size * movePerms.length);
  const p = new Array(n), q = new Array(n);
  for (let idx = 0; idx < size; idx++) {
    setPerm(p, idx, n);
    const base = idx * movePerms.length;
    for (let j = 0; j < movePerms.length; j++) {
      const perm = movePerms[j];
      for (let i = 0; i < n; i++) q[i] = p[perm[i]];
      table[base + j] = permIndexFast(q, n);
    }
  }
  return table;
}

function buildMoveTable(size, setFn, getFn, moves) {
  const table = new Int32Array(size * moves.length);
  const t = solvedState();
  for (let i = 0; i < size; i++) {
    const base = i * moves.length;
    for (let j = 0; j < moves.length; j++) {
      setFn(t, i);
      applyMove(t, moves[j]);
      table[base + j] = getFn(t);
    }
  }
  return table;
}

let TWIST_M, FLIP_M, SLICE_M, CP_M, UDEP_M, MEP_M, CP18_M;
let PR_TF, PR_FS, PR_TS, PR_CP, PR_UD;

// BFS pruning table. Index encoding uses padded strides so decoding is
// shifts/masks: idx = a*stride + b, stride a power of two > sizeB.
function bfsPrune(sizeA, stride, shift, moveA, nMovesA, moveB, nMovesB, moves, moveIdx) {
  const size = sizeA * stride;
  const table = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  const mask = stride - 1;
  table[0] = 0; queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = table[s] + 1;
    const a = (s >> shift) * nMovesA, b = (s & mask) * nMovesB;
    for (let i = 0; i < moves.length; i++) {
      const j = moveIdx ? moveIdx[moves[i]] : moves[i];
      const ns = (moveA[a + j] << shift) | moveB[b + j];
      if (table[ns] === 255) { table[ns] = d; queue[tail++] = ns; }
    }
  }
  return table;
}

// Partial permutation coordinate: positions of values 0,1,2 among 8 slots,
// ranked 0..335. Used for stronger phase-2 pruning tables.
function partial3Encode(p0, p1, p2) {
  return p0 * 42 + (p1 - (p1 > p0 ? 1 : 0)) * 6 +
    (p2 - (p2 > p0 ? 1 : 0) - (p2 > p1 ? 1 : 0));
}
function buildPartial3Table(movePerms) {
  const table = new Int32Array(336 * movePerms.length);
  const arr = new Array(8), narr = new Array(8);
  for (let idx = 0; idx < 336; idx++) {
    // decode positions
    const p0 = (idx / 42) | 0, rem = idx % 42;
    const r1 = (rem / 6) | 0, r2 = rem % 6;
    const avail = [0,1,2,3,4,5,6,7].filter((x) => x !== p0);
    const p1 = avail[r1];
    const avail2 = avail.filter((x) => x !== p1);
    const p2 = avail2[r2];
    let fill = 3;
    for (let i = 0; i < 8; i++) {
      arr[i] = i === p0 ? 0 : i === p1 ? 1 : i === p2 ? 2 : fill++;
    }
    for (let j = 0; j < movePerms.length; j++) {
      const perm = movePerms[j];
      for (let i = 0; i < 8; i++) narr[i] = arr[perm[i]];
      table[idx * movePerms.length + j] =
        partial3Encode(narr.indexOf(0), narr.indexOf(1), narr.indexOf(2));
    }
  }
  return table;
}
let UDEP3_M, CP3_M;
function buildTables() {
  const T0 = globalThis.__timing ? Date.now() : 0;
  const mark = (n) => { if (T0) console.log(n, Date.now() - T0); };
  TWIST_M = buildMoveTable(N_TWIST, setTwist, twistOf, ALL18);
  FLIP_M = buildMoveTable(N_FLIP, setFlip, flipOf, ALL18);
  SLICE_M = buildMoveTable(N_SLICE, setSlice, sliceOf, ALL18);
  mark('coord tables');
  CP_M = buildPermTable(N_CP, 8, MOVES2.map((m) => CP_MOVE[m]));
  UDEP_M = buildPermTable(N_UDEP, 8, MOVES2.map((m) => EP_MOVE[m].subarray(0, 8)));
  MEP_M = buildPermTable(N_MEP, 4, MOVES2.map((m) => {
    const a = new Int8Array(4);
    for (let i = 0; i < 4; i++) a[i] = EP_MOVE[m][8 + i] - 8;
    return a;
  }));
  CP18_M = buildPermTable(N_CP, 8, ALL18.map((m) => CP_MOVE[m]));
  UDEP3_M = buildPartial3Table(MOVES2.map((m) => EP_MOVE[m].subarray(0, 8)));
  CP3_M = buildPartial3Table(MOVES2.map((m) => CP_MOVE[m]));
  mark('perm tables');
  initWasm();
  if (wasmEx) {
    // Pruning tables by BFS inside the kernel, then copy back for JS use.
    const W = WLAYOUT;
    const bfs = (sizeA, shift, moveA, nA, moveB, nB, tableOff, tableSize, movesOff, movesLen, moveIdxOff) => {
      wasmMem.fill(255, tableOff, tableOff + tableSize);
      wasmEx.bfs(sizeA, shift, moveA, nA, moveB, nB, tableOff, movesOff, movesLen, moveIdxOff);
      return wasmMem.slice(tableOff, tableOff + tableSize);
    };
    for (let m = 0; m < 18; m++) wasmMem[200 + m] = m;
    MOVES2.forEach((m, j) => { wasmMem[220 + j] = m; wasmMem[240 + j] = j; });
    PR_TF = bfs(N_TWIST, 11, W.TWIST_M, 18, W.FLIP_M, 18, W.PR_TF, N_TWIST * 2048, 200, 18, -1);
    PR_FS = bfs(N_FLIP, 9, W.FLIP_M, 18, W.SLICE_M, 18, W.PR_FS, N_FLIP * 512, 200, 18, -1);
    PR_TS = bfs(N_TWIST, 9, W.TWIST_M, 18, W.SLICE_M, 18, W.PR_TS, N_TWIST * 512, 200, 18, -1);
    PR_CP = bfs(N_CP, 5, W.CP_M, 10, W.MEP_M, 10, W.PR_CP, N_CP * 32, 240, 10, -1);
    PR_UD = bfs(N_UDEP, 5, W.UDEP_M, 10, W.MEP_M, 10, W.PR_UD, N_UDEP * 32, 240, 10, -1);
    bfs(N_CP, 9, W.CP_M, 10, W.UDEP3_M, 10, W.PR_CP3, N_CP * 512, 240, 10, -1);
  } else {
    PR_TF = bfsPrune(N_TWIST, 2048, 11, TWIST_M, 18, FLIP_M, 18, ALL18, null);
    PR_FS = bfsPrune(N_FLIP, 512, 9, FLIP_M, 18, SLICE_M, 18, ALL18, null);
    PR_TS = bfsPrune(N_TWIST, 512, 9, TWIST_M, 18, SLICE_M, 18, ALL18, null);
    PR_CP = bfsPrune(N_CP, 32, 5, CP_M, 10, MEP_M, 10, MOVES2, MOVE2_INDEX);
    PR_UD = bfsPrune(N_UDEP, 32, 5, UDEP_M, 10, MEP_M, 10, MOVES2, MOVE2_INDEX);
  }
  mark('prune tables');
}

// Allowed next moves after a move of face `last` (6 = none): no same face,
// and only canonical order of opposite pairs (U before D, R before L,
// F before B).
function allowedMoves(moves) {
  const out = [];
  for (let last = 0; last <= 6; last++) {
    const list = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last !== 6 && (f === last || (last >= 3 && f === last - 3))) continue;
      list.push(m);
    }
    out.push(Int8Array.from(list));
  }
  return out;
}
const NEXT1 = allowedMoves(ALL18);
const NEXT2 = allowedMoves(MOVES2);

// ---------------------------------------------------------------- search
// Tunables (set by benchmarks; deterministic constants in the entry).
const OPT = {
  phase2Cap: 20000,     // max phase-2 nodes per phase-1 endpoint
  levelCapFrac: 0.75,   // max fraction of budget per phase-1 level
  firstPhase2Cap: 4000000,
  seed: 0,              // nonzero: shuffle move order deterministically
  useFS: 1, useTS: 1,   // phase-1 prune tables beyond twist*flip
  orderMode: 13,        // sort phase-1 children by bound, shallow depth only
  planMode: 1,          // symmetry ticket plan
  allocMode: 2,         // round-robin ticket allocation across cubes
};

// Solve one cube state. budget = node cap. bestInit = only solutions
// strictly shorter than this count (pass 23 for a fresh solve).
// Returns {moves|null, nodes}.
function solveCubeJS(cube, budget, bestInit) {
  const TWm = TWIST_M, FLm = FLIP_M, SLm = SLICE_M, CPm = CP_M, UDm = UDEP_M, MEm = MEP_M, CP18m = CP18_M;
  const prTF = PR_TF, prFS = PR_FS, prTS = PR_TS, prCP = PR_CP, prUD = PR_UD;
  let p1nodes = 0, p2nodes = 0;
  let NEXT1s = NEXT1, NEXT2s = NEXT2;
  if (OPT.seed) {
    let rng = (OPT.seed * 2654435761) >>> 0;
    const shuf = (lists) => lists.map((l) => {
      const a = Array.from(l);
      for (let i = a.length - 1; i > 0; i--) {
        rng = (rng * 1664525 + 1013904223) >>> 0;
        const j = rng % (i + 1); const tmp = a[i]; a[i] = a[j]; a[j] = tmp;
      }
      return Int8Array.from(a);
    });
    NEXT1s = shuf(NEXT1); NEXT2s = shuf(NEXT2);
  }
  const tw0 = twistOf(cube), fl0 = flipOf(cube), sl0 = sliceOf(cube);
  const cp0 = cpOf(cube);
  let nodes = 0, stop = false, levelStop = false, levelNodes = 0, levelCap = Infinity;
  let best = null, bestLen = bestInit || 23;
  const path = new Int8Array(40);
  const epA = new Int8Array(12), epB = new Int8Array(12);
  let endpoints = 0, firstEndpoint = true, minLB = 99;

  function dist2lb(cp, udep, mep) {
    const a = prCP[(cp << 5) | mep], b = prUD[(udep << 5) | mep];
    return a > b ? a : b;
  }

  // Exact-depth phase-2 IDA*; cap = node allowance for this endpoint.
  let p2cap = 0, p2used = 0, p2abort = false;
  function phase2(depth, togo, cp, udep, mep, lastFace, d1) {
    if (++p2used > p2cap) { p2abort = true; return false; }
    if (togo === 0) return cp === 0 && udep === 0 && mep === 0;
    const moves = NEXT2s[lastFace], nt = togo - 1;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i], j = MOVE2_INDEX[m];
      const ncp = CPm[cp * 10 + j], nud = UDm[udep * 10 + j], nme = MEm[mep * 10 + j];
      if (prCP[(ncp << 5) | nme] > nt || prUD[(nud << 5) | nme] > nt) continue;
      path[d1 + depth] = m;
      if (phase2(depth + 1, nt, ncp, nud, nme, (m / 3) | 0, d1)) return true;
      if (p2abort) return false;
    }
    return false;
  }

  function endpoint(depth, cp, lastFace) {
    endpoints++;
    nodes += 40; levelNodes += 40; // charge endpoint work to the budget
    // Replay edge permutation along the phase-1 path.
    let src = epA, dst = epB;
    for (let i = 0; i < 12; i++) src[i] = cube.ep[i];
    for (let d = 0; d < depth; d++) {
      const epm = EP_MOVE[path[d]];
      for (let k = 0; k < 12; k++) dst[k] = src[epm[k]];
      const tmp = src; src = dst; dst = tmp;
    }
    const epStack = src, off = 0;
    // udep: perm of ep[0..7] (values 0..7 in G1); mep: perm of ep[8..11]
    let udep = 0;
    for (let i = 0; i < 8; i++) {
      let c = 0;
      const v = epStack[off + i];
      for (let j = i + 1; j < 8; j++) if (epStack[off + j] < v) c++;
      udep += c * FACT[7 - i];
    }
    let mep = 0;
    for (let i = 0; i < 4; i++) {
      let c = 0;
      const v = epStack[off + 8 + i];
      for (let j = i + 1; j < 4; j++) if (epStack[off + 8 + j] < v) c++;
      mep += c * FACT[3 - i];
    }
    const d2min = dist2lb(cp, udep, mep);
    if (depth + d2min < minLB) minLB = depth + d2min;
    if (depth + d2min >= bestLen) return;
    p2cap = firstEndpoint ? Math.min(OPT.firstPhase2Cap, budget) : OPT.phase2Cap;
    p2used = 0; p2abort = false;
    for (let d2 = d2min; depth + d2 < bestLen; d2++) {
      if (phase2(0, d2, cp, udep, mep, lastFace, depth)) {
        best = Array.from(path.subarray(0, depth + d2));
        bestLen = depth + d2;
        break;
      }
      if (p2abort) break;
    }
    nodes += p2used; p2nodes += p2used;
    firstEndpoint = false;
    if (nodes > budget) stop = true;
    else if (levelNodes + p2used > levelCap) levelStop = true;
    levelNodes += p2used;
  }

  function phase1(depth, togo, tw, fl, sl, lastFace, cp) {
    if (togo === 0) {
      if (depth > 0 && IS_MOVE2[path[depth - 1]]) return;
      endpoint(depth, cp, lastFace);
      return;
    }
    const moves = NEXT1s[lastFace], nt = togo - 1;
    const tw18 = tw * 18, fl18 = fl * 18, sl18 = sl * 18, cp18 = cp * 18;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const ntw = TWm[tw18 + m], nfl = FLm[fl18 + m], nsl = SLm[sl18 + m];
      if (prTF[(ntw << 11) | nfl] > nt) continue;
      if (prFS[(nfl << 9) | nsl] > nt) continue;
      if (prTS[(ntw << 9) | nsl] > nt) continue;
      nodes++; levelNodes++; p1nodes++;
      if (nodes > budget) { stop = true; return; }
      if (levelNodes > levelCap) { levelStop = true; return; }
      path[depth] = m;
      phase1(depth + 1, nt, ntw, nfl, nsl, (m / 3) | 0, CP18m[cp18 + m]);
      if (stop || levelStop) return;
    }
  }

  const d1min = Math.max(prTF[(tw0 << 11) | fl0], prFS[(fl0 << 9) | sl0], prTS[(tw0 << 9) | sl0]);
  for (let d1 = d1min; d1 < bestLen && !stop; d1++) {
    levelNodes = 0; levelStop = false;
    levelCap = Math.max(200000, Math.floor(budget * OPT.levelCapFrac));
    phase1(0, d1, tw0, fl0, sl0, 6, cp0);
    if (bestLen <= d1min) break;
  }
  return { moves: best, nodes, endpoints, p1nodes, p2nodes, minLB };
}



// ---------------------------------------------------------- WASM kernel
// Hand-generated WebAssembly search kernel (see gen_wasm.py in the build
// directory; the binary is embedded here as base64). Same search semantics
// and node counting as solveCubeJS, at a much higher node rate. Tables are
// written into linear memory at fixed offsets after buildTables().
const KERNEL_B64 = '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';
const WLAYOUT = { TWIST_M: 4096, FLIP_M: 82880, SLICE_M: 156608, CP_M: 174464,
  UDEP_M: 980864, MEP_M: 1787264, CP18_M: 1787776, PR_TF: 1787840,
  PR_FS: 6266816, PR_TS: 7315392, PR_CP: 8435136, PR_UD: 9725376,
  NEXT1: 11015616, NEXT1_LEN: 11015744, NEXT2: 11015808, NEXT2_LEN: 11015936,
  MOVE2_INDEX: 11016000, IS_MOVE2: 11016064, FACE_OF: 11016128,
  EP_MOVE: 11016192, FACT: 11016448, CP_MOVE: 11016512,
  UDEP3_M: 11016704, CP3_M: 11023424, PR_CP3: 11030144, PR_UD3: 31673984 };
let wasmEx = null, wasmMem = null;
function initWasm() {
  try {
    const bin = Buffer.from(KERNEL_B64, 'base64');
    const mod = new WebAssembly.Module(bin);
    const inst = new WebAssembly.Instance(mod, {});
    wasmEx = inst.exports;
    wasmMem = new Uint8Array(wasmEx.memory.buffer);
    const w32 = (table, off) => {
      new Uint16Array(wasmEx.memory.buffer, off, table.length).set(table);
    };
    const w8 = (table, off) => { wasmMem.set(table, off); };
    w32(TWIST_M, WLAYOUT.TWIST_M); w32(FLIP_M, WLAYOUT.FLIP_M);
    w32(SLICE_M, WLAYOUT.SLICE_M); w32(CP_M, WLAYOUT.CP_M);
    w32(UDEP_M, WLAYOUT.UDEP_M); w32(MEP_M, WLAYOUT.MEP_M);
    w32(UDEP3_M, WLAYOUT.UDEP3_M); w32(CP3_M, WLAYOUT.CP3_M);
    w8(MOVE2_INDEX, WLAYOUT.MOVE2_INDEX); w8(IS_MOVE2, WLAYOUT.IS_MOVE2);
    for (let m = 0; m < 18; m++) {
      wasmMem[WLAYOUT.FACE_OF + m] = (m / 3) | 0;
      wasmMem.set(EP_MOVE[m], WLAYOUT.EP_MOVE + m * 12);
      wasmMem.set(CP_MOVE[m], WLAYOUT.CP_MOVE + m * 8);
    }
    new Int32Array(wasmEx.memory.buffer, WLAYOUT.FACT, 9).set(FACT);
  } catch (e) {
    if (globalThis.__timing) console.log('wasm init failed', e);
    wasmEx = null; wasmMem = null;
  }
}
function writeNextLists(seed) {
  let lists1 = NEXT1, lists2 = NEXT2;
  if (seed) {
    let rng = (seed * 2654435761) >>> 0;
    const shuf = (lists) => lists.map((l) => {
      const a = Array.from(l);
      for (let i = a.length - 1; i > 0; i--) {
        rng = (rng * 1664525 + 1013904223) >>> 0;
        const j = rng % (i + 1); const tmp = a[i]; a[i] = a[j]; a[j] = tmp;
      }
      return Int8Array.from(a);
    });
    lists1 = shuf(NEXT1); lists2 = shuf(NEXT2);
  }
  for (let last = 0; last <= 6; last++) {
    wasmMem.set(lists1[last], WLAYOUT.NEXT1 + last * 18);
    wasmMem[WLAYOUT.NEXT1_LEN + last] = lists1[last].length;
    wasmMem.set(lists2[last], WLAYOUT.NEXT2 + last * 18);
    wasmMem[WLAYOUT.NEXT2_LEN + last] = lists2[last].length;
  }
}
function solveCube(cube, budget, bestInit) {
  if (!wasmEx) return solveCubeJS(cube, budget, bestInit);
  const tw0 = twistOf(cube), fl0 = flipOf(cube), sl0 = sliceOf(cube), cp0 = cpOf(cube);
  const d1min = Math.max(PR_TF[(tw0 << 11) | fl0], PR_FS[(fl0 << 9) | sl0], PR_TS[(tw0 << 9) | sl0]);
  writeNextLists(OPT.seed);
  for (let i = 0; i < 12; i++) wasmMem[96 + i] = cube.ep[i];
  for (let i = 0; i < 8; i++) wasmMem[112 + i] = cube.cp[i];
  const levelCap = Math.max(OPT.levelCapMin ?? 200000, Math.floor(budget * OPT.levelCapFrac));
  const bestLen = wasmEx.solve(tw0, fl0, sl0, cp0, budget, bestInit || 23, d1min,
    OPT.phase2Cap, levelCap, Math.min(OPT.firstPhase2Cap, budget), OPT.useFS, OPT.useTS, OPT.orderMode || 0, OPT.endpointCharge ?? 40);
  const nodes = wasmEx.getNodes(), endpoints = wasmEx.getEndpoints(), minLB = wasmEx.getMinLB();
  const moves = bestLen < (bestInit || 23)
    ? Array.from(wasmMem.subarray(128, 128 + bestLen)) : null;
  return { moves, nodes, endpoints, minLB };
}

// Variant order: axis representatives first (identity, R-up, F-up rotations),
// then remaining rotations, then reflections.
function variantOrder() {
  const order = [];
  const used = new Set();
  for (const axisFace of [0, 1, 2]) {
    const ri = ROTATIONS.findIndex((r, i) => !used.has(i) && !r.mirror && r.faceMap[0] === axisFace);
    if (ri >= 0) { order.push(ri); used.add(ri); }
  }
  for (let pass = 0; pass < 2; pass++) {
    for (let ri = 0; ri < ROTATIONS.length; ri++) {
      if (used.has(ri) || ROTATIONS[ri].mirror !== (pass === 1)) continue;
      order.push(ri); used.add(ri);
    }
  }
  return order;
}
// Solve cube under symmetry ri (and optionally its inverse); returns moves
// in the original cube's notation.
function solveVariant(cube, ri, inv, budget, bestInit, seed) {
  let state = rotateCube(cube, ri);
  if (inv) state = inverseState(state);
  const prevSeed = OPT.seed;
  OPT.seed = seed || 0;
  const r = solveCube(state, budget, bestInit);
  OPT.seed = prevSeed;
  if (!r.moves) return r;
  let sol = r.moves;
  if (inv) sol = sol.slice().reverse().map((m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3]);
  return { ...r, moves: unrotateMoves(sol, ri) };
}

// ---------------------------------------------------------------- driver
const TOTAL_NODE_BUDGET = 150000000;
const TICKET_NODES = 1500000; // overridden by OPT.ticketNodes in tests

// Solve a set of cubes within a total node budget. Work is issued as
// tickets: one symmetry variant + move-order seed at a fixed node budget.
// Tickets go to the cube with the longest current solution first, so easy
// cubes stop consuming budget once they are short.
function solveSet(cubes, totalBudget) {
  const order = variantOrder();
  const axis = order.slice(0, 3).flatMap((ri) => [[ri, false], [ri, true]]);
  const rest = order.slice(3).flatMap((ri) => [[ri, false], [ri, true]]);
  const ticketPlan = [];
  if (OPT.planMode === 1) {
    for (const [ri, inv] of axis) ticketPlan.push([ri, inv, 7]);
    for (const [ri, inv] of rest.slice(0, 24)) ticketPlan.push([ri, inv, 7]);
    for (const seed of [101, 202, 303, 404]) {
      for (const [ri, inv] of axis) ticketPlan.push([ri, inv, seed]);
    }
    for (const [ri, inv] of rest.slice(24)) ticketPlan.push([ri, inv, 7]);
  } else if (OPT.planMode === 2) {
    for (const [ri, inv] of axis) ticketPlan.push([ri, inv, 7]);
    for (const [ri, inv] of rest) ticketPlan.push([ri, inv, 7]);
    for (const seed of [101, 202, 303, 404]) {
      for (const [ri, inv] of axis) ticketPlan.push([ri, inv, seed]);
    }
  } else if (OPT.planMode === 3) {
    for (const seed of [7, 101]) {
      for (const [ri, inv] of axis) ticketPlan.push([ri, inv, seed]);
    }
    for (const [ri, inv] of rest.slice(0, 24)) ticketPlan.push([ri, inv, 7]);
    for (const seed of [202, 303, 404, 505]) {
      for (const [ri, inv] of axis) ticketPlan.push([ri, inv, seed]);
    }
    for (const [ri, inv] of rest.slice(24)) ticketPlan.push([ri, inv, 7]);
  } else {
    for (const seed of [7, 101, 202, 303]) {
      for (const [ri, inv] of axis) ticketPlan.push([ri, inv, seed]);
    }
    for (const [ri, inv] of rest) ticketPlan.push([ri, inv, 7]);
    for (const seed of [404, 505, 606, 707, 808, 909]) {
      for (const [ri, inv] of axis) ticketPlan.push([ri, inv, seed]);
    }
  }
  const solutions = new Array(cubes.length).fill(null);
  const ticketIdx = new Array(cubes.length).fill(0);
  let remaining = totalBudget;
  while (remaining > 0) {
    // pick cube: unsolved first, then longest solution, then least tickets
    let pick = -1, pickKey = null;
    const stopLen = OPT.stopLen ?? 15;
    for (let i = 0; i < cubes.length; i++) {
      if (ticketIdx[i] >= ticketPlan.length) continue;
      const len = solutions[i] ? solutions[i].length : 99;
      if (len <= stopLen) continue;
      let key;
      if (len >= 99) key = [1e9, -ticketIdx[i]];
      else if (OPT.allocMode === 1) key = [-len, -ticketIdx[i]]; // shortest first
      else if (OPT.allocMode === 2) key = [-ticketIdx[i], len]; // round robin
      else if (OPT.allocMode === 3) { // marginal score gain at par=15
        const f = (m) => 200 + 800 * Math.min(1, 15 / m) ** 2;
        key = [f(len - 1) - f(len), len];
      } else if (OPT.allocMode === 4) { // gain per ticket decay: gain / (1+tickets/8)
        const f = (m) => 200 + 800 * Math.min(1, 15 / m) ** 2;
        key = [(f(len - 1) - f(len)) / (1 + ticketIdx[i] / 8), len];
      } else if (OPT.allocMode === 5) key = [-ticketIdx[i] / Math.max(1, len - 13), len];
      else if (OPT.allocMode === 6) key = [-(ticketIdx[i] + (20 - len) * 2), len];
      else if (OPT.allocMode === 7) key = [-ticketIdx[i] / Math.max(1, len - 15), len];
      else key = [len, -ticketIdx[i]];
      if (!pickKey || key[0] > pickKey[0] || (key[0] === pickKey[0] && key[1] > pickKey[1])) {
        pick = i; pickKey = key;
      }
    }
    if (pick < 0) break;
    const [ri, inv, seed] = ticketPlan[ticketIdx[pick]++];
    const budget = Math.min(OPT.ticketNodes || TICKET_NODES, remaining);
    const cur = solutions[pick];
    const r = solveVariant(cubes[pick], ri, inv, budget, cur ? cur.length : 23,
      OPT.seedMode === 1 ? seed * 31 + ticketIdx[pick] * 37 : seed + ticketIdx[pick]);
    remaining -= r.nodes;
    if (r.moves && (!cur || r.moves.length < cur.length)) solutions[pick] = r.moves;
  }
  return solutions;
}

function main() {
  buildTables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const cubes = ids.map((id) => {
    const cube = fromFacelets(readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    return cube;
  });
  const solutions = solveSet(cubes, TOTAL_NODE_BUDGET);
  for (let k = 0; k < ids.length; k++) {
    mkdirSync(join(outputDir, ids[k]), { recursive: true });
    writeFileSync(join(outputDir, ids[k], 'solution.txt'),
      (solutions[k] ?? []).map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();

function boundStats() {
  const stats = (off, size) => {
    let mx = 0, filled = 0;
    for (let i = 0; i < size; i++) { const v = wasmMem[off + i]; if (v !== 255) { filled++; if (v > mx) mx = v; } }
    return { filled, mx, at0: wasmMem[off] };
  };
  return { cp3: stats(WLAYOUT.PR_CP3, N_CP * 512), ud3: stats(WLAYOUT.PR_UD3, N_UDEP * 512) };
}
function debugTables() { return { TWIST_M, FLIP_M, SLICE_M, CP_M, UDEP_M, MEP_M, CP18_M, EP_MOVE, PR_TF, PR_FS, PR_TS, PR_CP, PR_UD, UDEP3_M, CP3_M, wasmOk: !!wasmEx }; }
export { solvedState, applyMove, toFacelets, fromFacelets, inverseState, buildTables, solveCube, MOVE_NAMES, OPT,
  twistOf, flipOf, sliceOf, cpOf, udepOf, mepOf, debugTables, rotateCube, unrotateMoves, ROTATIONS, variantOrder, solveVariant, solveSet, boundStats };
