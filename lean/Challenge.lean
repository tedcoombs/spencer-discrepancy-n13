import Mathlib

/-!
# Order 13, ternary Spencer discrepancy: the statement

Every 13 × 13 matrix with entries in {-1, 0, 1} has a signing of its columns
for which every row sum has absolute value at most 6.

This file states the theorem and proves nothing. It imports only Mathlib.
-/

namespace Spencer13

/-- The entries of `A` are all `-1`, `0` or `1`. -/
def IsTernary (A : Matrix (Fin 13) (Fin 13) ℤ) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

/-- `x` gives each column the sign `1` or `-1`. -/
def IsSigning (x : Fin 13 → ℤ) : Prop :=
  ∀ j, x j = 1 ∨ x j = -1

/-- The largest absolute row sum of `A` under the signing `x` is at most `d`. -/
def RowSumsWithin (A : Matrix (Fin 13) (Fin 13) ℤ) (x : Fin 13 → ℤ) (d : ℤ) : Prop :=
  ∀ i, |∑ j, A i j * x j| ≤ d

/-- **Main statement.** Every ternary 13 × 13 matrix has a signing with all
absolute row sums at most 6. -/
def MainStatement : Prop :=
  ∀ A : Matrix (Fin 13) (Fin 13) ℤ, IsTernary A →
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6

theorem main : MainStatement := by
  sorry

end Spencer13
