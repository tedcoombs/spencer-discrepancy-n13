import Mathlib
import Challenge
import Solution

/-!
# Order 13, ternary Spencer discrepancy: the counting case

`at_most_five_full`: a ternary 13 × 13 matrix with at most five rows free of zeros has a
signing with all absolute row sums at most 6. Proof by counting the binary words that are
bad for some row.
-/

namespace Spencer13

open Finset Polynomial

/-- The entries of the row `r` are all `-1`, `0` or `1`. -/
def Tern (r : Fin 13 → ℤ) : Prop := ∀ j, r j = -1 ∨ r j = 0 ∨ r j = 1

/-- Number of columns where the signed entry is `+1`. -/
def plus (r : Fin 13 → ℤ) (b : Fin 13 → Bool) : ℕ :=
  (univ.filter fun j => r j * signOf b j = 1).card

/-- Number of nonzero entries of the row. -/
def supp (r : Fin 13 → ℤ) : ℕ := (univ.filter fun j => r j ≠ 0).card

lemma supp_le (r : Fin 13 → ℤ) : supp r ≤ 13 := by
  simpa [supp] using (card_le_univ (univ.filter fun j : Fin 13 => r j ≠ 0))

lemma supp_le_of_zero (r : Fin 13 → ℤ) (j : Fin 13) (hj : r j = 0) : supp r ≤ 12 := by
  have h : (univ.filter fun j : Fin 13 => r j ≠ 0) ⊂ univ := by
    rw [Finset.filter_ssubset]
    exact ⟨j, mem_univ j, by simp [hj]⟩
  have := Finset.card_lt_card h
  simp only [card_univ, Fintype.card_fin] at this
  unfold supp
  omega

lemma plus_le (r : Fin 13 → ℤ) (b : Fin 13 → Bool) : plus r b ≤ 13 := by
  simpa [plus] using (card_le_univ (univ.filter fun j : Fin 13 => r j * signOf b j = 1))

/-- The row sum is `2 * plus - supp`. -/
lemma rowSum_eq_plus (r : Fin 13 → ℤ) (hr : Tern r) (b : Fin 13 → Bool) :
    ∑ j, r j * signOf b j = 2 * (plus r b : ℤ) - supp r := by
  have h : ∀ j, r j * signOf b j =
      2 * (if r j * signOf b j = 1 then (1 : ℤ) else 0) - (if r j ≠ 0 then 1 else 0) := by
    intro j
    rcases hr j with h | h | h <;> cases hb : b j <;> simp [signOf, h, hb]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  rfl

/-- Generating function of `plus r` over all binary words. -/
lemma genfun (r : Fin 13 → ℤ) (hr : Tern r) :
    ∑ b : Fin 13 → Bool, (X : ℕ[X]) ^ plus r b
      = (2 ^ (13 - supp r) : ℕ) • (1 + X) ^ supp r := by
  have h1 : ∀ b : Fin 13 → Bool, (X : ℕ[X]) ^ plus r b
      = ∏ j, (if r j * (if b j then (1 : ℤ) else -1) = 1 then (X : ℕ[X]) else 1) := by
    intro b
    rw [Finset.prod_ite]
    simp [plus, signOf]
  have h2 : ∀ j, (∑ c : Bool, (if r j * (if c then (1 : ℤ) else -1) = 1 then (X : ℕ[X]) else 1))
      = if r j ≠ 0 then 1 + X else 2 := by
    intro j
    rcases hr j with h | h | h <;> simp [h, add_comm, one_add_one_eq_two]
  have h3 : (univ.filter fun j : Fin 13 => ¬ r j ≠ 0).card = 13 - supp r := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin 13))) (fun j => r j ≠ 0)
    simp only [card_univ, Fintype.card_fin] at this
    unfold supp
    omega
  rw [Finset.sum_congr rfl (fun b _ => h1 b)]
  have h4 := Finset.prod_univ_sum (fun _ : Fin 13 => (univ : Finset Bool))
    (fun j c => (if r j * (if c then (1 : ℤ) else -1) = 1 then (X : ℕ[X]) else 1))
  rw [Fintype.piFinset_univ] at h4
  rw [← h4, Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, h3, nsmul_eq_mul, mul_comm]
  simp [supp]

/-- The number of words with a given `plus` count. -/
lemma card_plus_eq (r : Fin 13 → ℤ) (hr : Tern r) (m : ℕ) :
    (univ.filter fun b : Fin 13 → Bool => plus r b = m).card
      = 2 ^ (13 - supp r) * (supp r).choose m := by
  have h := congrArg (fun p : ℕ[X] => p.coeff m) (genfun r hr)
  simp only [finsetSum_coeff, coeff_X_pow, coeff_smul, coeff_one_add_X_pow, smul_eq_mul,
    Nat.cast_id] at h
  rw [← h, Finset.card_filter]
  exact Finset.sum_congr rfl (fun b _ => by simp [eq_comm])

/-- Words on which the row sum has absolute value at least 7. -/
def badSet (r : Fin 13 → ℤ) : Finset (Fin 13 → Bool) :=
  univ.filter fun b => supp r + 7 ≤ 2 * plus r b ∨ 2 * plus r b + 7 ≤ supp r

/-- The number of bad words for a row with `k` nonzero entries. -/
def W (k : ℕ) : ℕ :=
  ∑ m ∈ range 14, if k + 7 ≤ 2 * m ∨ 2 * m + 7 ≤ k then 2 ^ (13 - k) * k.choose m else 0

lemma card_badSet (r : Fin 13 → ℤ) (hr : Tern r) : (badSet r).card = W (supp r) := by
  have hmaps : ∀ b ∈ badSet r, plus r b ∈ range 14 := by
    intro b _
    have := plus_le r b
    simp only [mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  unfold W
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs with hc
  · rw [← card_plus_eq r hr m]
    congr 1
    ext b
    simp only [badSet, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hc, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb h
    simp only [badSet, mem_filter, mem_univ, true_and] at hb
    rw [h] at hb
    exact hc hb

lemma W_le_756 (k : ℕ) (hk : k ≤ 13) : W k ≤ 756 := by
  interval_cases k <;> decide

lemma W_le_536 (k : ℕ) (hk : k ≤ 12) : W k ≤ 536 := by
  interval_cases k <;> decide

lemma abs_le_six_of_not_bad (r : Fin 13 → ℤ) (hr : Tern r) (b : Fin 13 → Bool)
    (hb : b ∉ badSet r) : |∑ j, r j * signOf b j| ≤ 6 := by
  rw [rowSum_eq_plus r hr b]
  simp only [badSet, mem_filter, mem_univ, true_and] at hb
  rw [abs_le]
  omega

theorem at_most_five_full (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    [DecidablePred fun i => ∀ j, A i j ≠ 0]
    (hfew : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 5) :
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6 := by
  by_contra hno
  have hcover : (univ : Finset (Fin 13 → Bool)) ⊆ univ.biUnion (fun i => badSet (A i)) := by
    intro b _
    by_contra hb
    apply hno
    refine ⟨signOf b, signOf_isSigning b, fun i => ?_⟩
    apply abs_le_six_of_not_bad (A i) (hA i) b
    intro hbi
    exact hb (mem_biUnion.2 ⟨i, mem_univ i, hbi⟩)
  have h1 := Finset.card_le_card hcover
  have h2 : (univ.biUnion (fun i => badSet (A i))).card ≤ ∑ i, (badSet (A i)).card :=
    Finset.card_biUnion_le
  have h3 : ∀ i, (badSet (A i)).card ≤ 536 + if (∀ j, A i j ≠ 0) then 220 else 0 := by
    intro i
    rw [card_badSet (A i) (hA i)]
    split_ifs with hf
    · exact W_le_756 _ (supp_le _)
    · push Not at hf
      obtain ⟨j, hj⟩ := hf
      simpa using W_le_536 _ (supp_le_of_zero (A i) j hj)
  have h4 : ∑ i, (badSet (A i)).card
      ≤ ∑ i : Fin 13, (536 + if (∀ j, A i j ≠ 0) then 220 else 0) :=
    Finset.sum_le_sum (fun i _ => h3 i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h4
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
  have h5 : (univ : Finset (Fin 13 → Bool)).card = 8192 := by
    simp
  omega

end Spencer13
