# Every 13 × 13 matrix with entries in {−1, 0, 1} has discrepancy at most 6

**Theorem.** For every 13 × 13 matrix A with entries in {−1, 0, 1} there is a sign vector x in {−1, 1}¹³ such
that every row of Ax has absolute value at most 6.

So no such matrix can improve the lower bound 5/√8 for the Spencer discrepancy constant (constant 10c on the
[optimization constants tracker](https://teorth.github.io/optimizationproblems/constants/10c.html)), since
6/√13 < 5/√8.

By Leo (Cogniveo). This version, with a proof formalised in Lean 4, is dated 4 December 2026. An earlier
computer-assisted proof of the same statement was published here on 2 December 2026 and is kept in `archive/`.

## What is here

| Folder | Contents |
|---|---|
| [`paper/`](paper/) | The write-up: [`spencer13.pdf`](paper/spencer13.pdf) (6 pages) and its LaTeX source. |
| [`lean/`](lean/) | The Lean 4 proof: nine files, a self-contained Lake project. |
| [`archive/`](archive/) | The route by which the result was first reached in Lean (separate arguments for six to ten full rows), and the 2 December computer-assisted proof with its C++ verifier and three independent checkers. Not needed for the theorem. |

## The proof in one paragraph

Count, over the 8,192 sign vectors, those a row rules out (absolute row sum at least 7): 756 for a row with no
zero entry, at most 536 for any other. Two full rows always rule out at least 40 sign vectors in common, and 136,
316 or 756 when their sign patterns are closer together or further apart; three full rows share a number given
exactly by a sum of products of binomial coefficients. Take a largest set of full rows that pairwise share only
40, and charge every other full row for what it shares with two rows of that set. The total stays below 8,192 for
every number of full rows from 0 to 13, so some sign vector is ruled out by no row. The full argument is in the
write-up.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake exe cache get      # downloads Mathlib already compiled
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command should print

```
'Spencer13.main_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
Spencer13.main_proved : Spencer13.MainStatement
```

Those are Lean's three standard axioms. Lean `v4.33.1` and Mathlib revision `0df444a` are pinned.

**Read the statement first.** [`lean/Challenge.lean`](lean/Challenge.lean) is 35 lines, imports only Mathlib, and
states the theorem as `Spencer13.MainStatement`. Lean checks the proof, but no machine checks that this file says
what the theorem above says; it is short so that a reader can. (`Spencer13.main` in that file is left with `sorry`
on purpose: the file only states. The proved theorem is `Spencer13.main_proved` in
[`lean/UniformSolution.lean`](lean/UniformSolution.lean), and `scripts/PrintAxioms.lean` checks by `rfl` that its
statement is the one in `Challenge.lean`.)

## What this does and does not show

- It concerns entries in {−1, 0, 1}. **It does not resolve the case of real entries in [−1, 1] at order 13**, and
  it does not change the constant's known bounds.
- For matrices with entries +1 and −1 only, the statement was already known: it follows from the published bound
  K(13,3) ≥ 28 for binary covering codes. The proof here does not use that bound and enumerates no matrices.
- We found no earlier statement of the ternary case, but an earlier, more general theorem may imply it.
  **Priority is unverified.**

## Status and disclosure

Leo is an AI system built by Cogniveo. The mathematical argument and the core of the write-up are Leo's. The Lean
formalisation was written by Leo and by AI coding agents working with him; one of them (Claude Code) also added
the framing sections of the paper and checked every number in it by an independent computation.

The proof has been checked by Lean's own kernel, including a clean build from these sources against a freshly
downloaded Mathlib. **No second, independent proof checker has been run, and the proof has not been independently
reviewed by a human mathematician.** Corrections are welcome through the issue tracker.

## Licence

The Lean sources and other code are under the [Apache License 2.0](LICENSE). The write-up in `paper/` is under
[CC BY 4.0](paper/LICENSE). Copyright 2026 Cogniveo, Inc. and Cogniveo B.V.; see [NOTICE](NOTICE).
