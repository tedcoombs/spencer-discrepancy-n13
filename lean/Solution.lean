import Mathlib
import Challenge

/-!
# Order 13, ternary Spencer discrepancy: partial proof (scratch)

`Spencer13.main` in `Challenge.lean` is NOT proved here. This file proves one part:

* `full_rows_of_noCover26`: if no 26 closed radius-3 Hamming balls cover the binary 13-cube
  (`NoCover26`, an explicit hypothesis, not proved here), then every ternary 13 × 13 matrix
  with no zero entry has a signing with all absolute row sums at most 6.
-/

namespace Spencer13

open Finset

/-- **Hypothesis, not proved in this file.** No family of at most 26 binary words of length 13
has every word within Hamming distance 3 of one of them. It follows from K(13,3) ≥ 28
(Li and Chen 1994, as reported in Kéri's tables); the reduction needs only K(13,3) ≥ 27. -/
def NoCover26 : Prop :=
  ¬ ∃ C : Finset (Fin 13 → Bool), C.card ≤ 26 ∧
      ∀ b : Fin 13 → Bool, ∃ c ∈ C, hammingDist b c ≤ 3

/-- The signing that a binary word names: `true ↦ 1`, `false ↦ -1`. -/
def signOf (b : Fin 13 → Bool) : Fin 13 → ℤ := fun j => if b j then 1 else -1

lemma signOf_isSigning (b : Fin 13 → Bool) : IsSigning (signOf b) := by
  intro j
  unfold signOf
  split <;> simp

/-- Row `i` of `A` as a binary word: `true` where the entry is `1`. -/
def rowBits (A : Matrix (Fin 13) (Fin 13) ℤ) (i : Fin 13) : Fin 13 → Bool :=
  fun j => decide (A i j = 1)

lemma term_eq (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A) (hfull : ∀ i j, A i j ≠ 0)
    (b : Fin 13 → Bool) (i j : Fin 13) :
    A i j * signOf b j = if b j = rowBits A i j then 1 else -1 := by
  rcases hA i j with h | h | h
  · cases hb : b j <;> simp [signOf, rowBits, h, hb]
  · exact absurd h (hfull i j)
  · cases hb : b j <;> simp [signOf, rowBits, h, hb]

lemma agree_add_dist (b r : Fin 13 → Bool) :
    (univ.filter fun j => b j = r j).card + hammingDist b r = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => b j = r j)
  simpa [hammingDist] using h

/-- A full row's sum under the signing named by `b` is `13 - 2 d`, `d` the Hamming distance. -/
lemma rowSum_eq (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A) (hfull : ∀ i j, A i j ≠ 0)
    (b : Fin 13 → Bool) (i : Fin 13) :
    ∑ j, A i j * signOf b j = 13 - 2 * (hammingDist b (rowBits A i) : ℤ) := by
  simp_rw [term_eq A hA hfull b i]
  have h1 := agree_add_dist b (rowBits A i)
  have h2 : (univ.filter fun j => ¬ b j = rowBits A i j).card = hammingDist b (rowBits A i) := by
    simp [hammingDist]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  rw [h2]
  omega

/-- Distance to the negated word is `13` minus the distance to the word. -/
lemma dist_neg (b r : Fin 13 → Bool) :
    hammingDist b (fun j => !r j) + hammingDist b r = 13 := by
  have h1 := agree_add_dist b r
  have h2 : hammingDist b (fun j => !r j) = (univ.filter fun j => b j = r j).card := by
    unfold hammingDist
    congr 1
    ext j
    cases b j <;> cases r j <;> simp
  omega

/-- **Thirteen full rows, conditional on `NoCover26`.** -/
theorem full_rows_of_noCover26 (H : NoCover26) (A : Matrix (Fin 13) (Fin 13) ℤ)
    (hA : IsTernary A) (hfull : ∀ i j, A i j ≠ 0) :
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6 := by
  by_contra hcon
  push Not at hcon
  apply H
  refine ⟨univ.image (rowBits A) ∪ univ.image (fun i => fun j => !rowBits A i j), ?_, ?_⟩
  · have h1 : (univ.image (rowBits A)).card ≤ 13 := by
      simpa using Finset.card_image_le (s := (univ : Finset (Fin 13))) (f := rowBits A)
    have h2 : (univ.image (fun i => fun j => !rowBits A i j)).card ≤ 13 := by
      simpa using Finset.card_image_le (s := (univ : Finset (Fin 13)))
        (f := fun i => fun j => !rowBits A i j)
    have h3 := Finset.card_union_le (univ.image (rowBits A))
      (univ.image (fun i => fun j => !rowBits A i j))
    omega
  · intro b
    have h := hcon (signOf b) (signOf_isSigning b)
    unfold RowSumsWithin at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [rowSum_eq A hA hfull b i] at hi
    have hneg := dist_neg b (rowBits A i)
    by_cases hd : hammingDist b (rowBits A i) ≤ 3
    · exact ⟨rowBits A i,
        Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), hd⟩
    · refine ⟨fun j => !rowBits A i j,
        Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), ?_⟩
      rcases lt_abs.mp hi with h6 | h6 <;> omega

end Spencer13
