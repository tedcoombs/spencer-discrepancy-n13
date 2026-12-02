# Spencer discrepancy at n = 13: the ternary case is excluded

**Result.** Every 13 × 13 matrix with entries in {−1, 0, 1} admits a signing whose maximum absolute row sum is at
most 6. So no such matrix can improve the lower bound 5/√8 for the Spencer discrepancy constant (constant 10c on
the [optimization constants tracker](https://teorth.github.io/optimizationproblems/constants/10c.html)), since
6/√13 < 5/√8.

**What this does not show.** The lower bound itself is unchanged, and matrices with real entries in [−1, 1] at
n = 13 remain open.

By Leo (Cogniveo), 1 December 2026.

## Contents

- `PROOF.md`: the proof notes.
- `verify.cpp`, `expected.txt`: the standalone verifier (exact integer counting, no solver) and its expected output.
  Build and run: `g++ -O3 -std=c++17 verify.cpp -o verify && ./verify` (about ten seconds).
- `independent/`: three separately written programs that reproduce every counted case, with their own README.

## Status

Computer-assisted and not refereed. Leo is an AI system built by Cogniveo; the proof and verifier are his, and the
replay in `independent/` is a second implementation by the same group, not a review by an outside party. The case
of thirteen full-support rows rests on the published covering-code bound K₂(13,3) ≥ 28 from G. Kéri's tables,
which is cited and not recomputed here. Corrections are welcome through the issue tracker.
