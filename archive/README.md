# Archive

Nothing here is needed for the theorem; the proof is in `../lean/`.

- `staged-route/`: the Lean files by which the result was first reached on 4 December 2026, with separate
  arguments for six, seven, eight, nine and ten full rows (`EightFull.lean`, `NineFull.lean`, `TenFull.lean`),
  an intermediate file (`LargeFullAssembly.lean`) and the first complete assembly (`FinalSolution.lean`). They
  build on top of the files in `../lean/` (`Challenge`, `Solution`, `Counting`, `SixFull`, `SevenFull`,
  `BonferroniAny`, `Triple`) and were checked the same way; they are not part of the Lake project.
- `computer-assisted-2026-12-02/`: the earlier proof of the same statement. Its cases of six to twelve full rows
  are an exact integer enumeration in C++ (`verify.cpp`, `expected.txt`, and three separately written checkers
  in `independent/`), and its case of thirteen full rows rests on the published bound K(13,3) ≥ 28.
