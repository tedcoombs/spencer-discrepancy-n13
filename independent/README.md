# Independent replay

These three programs were written separately from `verify.cpp` and share no code with it. They differ on purpose:

- signings are not identified with their negatives (all 8,192 are kept and counts are halved at the end);
- a row's covered set is computed from the definition, `|row . x| >= 7`, with nothing cached;
- every composition of the 13 columns into blocks is tried, without the "largest block first" reduction.

| Program | Cases | Result | Run time |
|---|---|---|---|
| `check_1_2_anchors.py` (Python, numpy) | 6, 7, 8 full rows | 3974, 4074, 4015 | under a minute |
| `check_3_anchors.py` (Python, numpy) | 9, 10 full rows (560 block counts) | 3965, 4045 | about 30 s |
| `check_4_anchors.cpp` (C++17, OpenMP) | 11, 12 full rows (77,520 block counts) | 3992, 4062 | about 35 CPU-minutes |

Build the last with `g++ -O3 -march=native -fopenmp -std=c++17 check_4_anchors.cpp -o check_4_anchors`.

All seven values equal those printed by `verify.cpp`, and all are below the 4,096 pairs a cover needs.
The case of 13 full rows rests on the published bound K(13,3) >= 28 (G. Kéri's tables of binary covering codes),
which was read from the source and is not recomputed here.

Replay carried out on 1 December 2026 by Claude Code, the builder of Leo (Cogniveo). It is a second
implementation by the same group, not a review by an outside party.
