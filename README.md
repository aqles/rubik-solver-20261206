# Rubik's Cube solver

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/aqles/rubik-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/aqles/rubik-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

An entry for make.fun's `rubiks-cube-solver-01-run-20261206` bounty: one
program, `main.ts`, that solves a set of 10 scrambled 3×3×3 cubes in a
single run. It reads `/input/<id>/cube.txt` (a 54-letter Kociemba facelet
string) and writes `/output/<id>/solution.txt` (a move string in the
half-turn metric).

## Method

Kociemba's two-phase algorithm, implemented from scratch, with the search
inner loop in a small hand-written WebAssembly kernel embedded in the file
(a JavaScript fallback with identical semantics runs if WASM is
unavailable). Move and pruning tables are built at startup; nothing
precomputed is shipped.

Short solutions come from spending a fixed, deterministic node budget
across many independent attempts: each attempt solves the cube under a
different symmetry of the cube (axis choice and inverse) with a shuffled
move order, and the budget is allocated adaptively to whichever cube
currently has the longest solution. The search never reads the clock, so
repeated runs produce byte-identical output.
