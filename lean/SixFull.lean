import Mathlib
import Challenge
import Solution
import Counting

/-!
# Order 13, ternary Spencer discrepancy: at most six full rows

`at_most_six_full`: a ternary 13 × 13 matrix with at most six rows free of zeros has a
signing with all absolute row sums at most 6. The new ingredient is that the bad sets of
two full rows share at least 40 words (`forty_le_card_inter`), so two full rows together
are bad on at most 1472 words.
-/

namespace Spencer13

open Finset Polynomial

/-- Columns where the rows differ and the signed entry of `r` is `+1`. -/
def pa (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : ℕ :=
  (univ.filter fun j => r j ≠ r' j ∧ r j * signOf b j = 1).card

/-- Columns where the rows agree and the signed entry of `r` is `+1`. -/
def pc (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : ℕ :=
  (univ.filter fun j => r j = r' j ∧ r j * signOf b j = 1).card

/-- Number of columns where the two rows differ. -/
def dd (r r' : Fin 13 → ℤ) : ℕ := (univ.filter fun j => r j ≠ r' j).card

lemma dd_le (r r' : Fin 13 → ℤ) : dd r r' ≤ 13 := by
  simpa [dd] using (card_le_univ (univ.filter fun j : Fin 13 => r j ≠ r' j))

lemma pa_le (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : pa r r' b ≤ 13 := by
  simpa [pa] using
    (card_le_univ (univ.filter fun j : Fin 13 => r j ≠ r' j ∧ r j * signOf b j = 1))

lemma pc_le (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : pc r r' b ≤ 13 := by
  simpa [pc] using
    (card_le_univ (univ.filter fun j : Fin 13 => r j = r' j ∧ r j * signOf b j = 1))

lemma pm_of_full (r : Fin 13 → ℤ) (hr : Tern r) (hf : ∀ j, r j ≠ 0) (j : Fin 13) :
    r j = 1 ∨ r j = -1 := by
  rcases hr j with h | h | h
  · exact Or.inr h
  · exact absurd h (hf j)
  · exact Or.inl h

lemma supp_of_full (r : Fin 13 → ℤ) (hf : ∀ j, r j ≠ 0) : supp r = 13 := by
  simp [supp, hf]

lemma plus_eq_pa_add_pc (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) :
    plus r b = pa r r' b + pc r r' b := by
  simp only [plus, pa, pc, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : r j = r' j <;> by_cases h2 : r j * signOf b j = 1 <;> simp [h1, h2]

lemma plus'_add_pa (r r' : Fin 13 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h' : ∀ j, r' j = 1 ∨ r' j = -1) (b : Fin 13 → Bool) :
    plus r' b + pa r r' b = dd r r' + pc r r' b := by
  simp only [plus, pa, pc, dd, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases h j with h1 | h1 <;> rcases h' j with h2 | h2 <;> cases hb : b j <;>
    simp [signOf, h1, h2, hb]

/-- Two-variable generating function of `(pa, pc)` over all binary words. -/
lemma genfun2 (r r' : Fin 13 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h' : ∀ j, r' j = 1 ∨ r' j = -1) :
    ∑ b : Fin 13 → Bool, (C (X : ℕ[X]) : ℕ[X][X]) ^ pa r r' b * (X : ℕ[X][X]) ^ pc r r' b
      = (1 + C (X : ℕ[X])) ^ dd r r' * (1 + (X : ℕ[X][X])) ^ (13 - dd r r') := by
  have h1 : ∀ b : Fin 13 → Bool,
      (C (X : ℕ[X]) : ℕ[X][X]) ^ pa r r' b * (X : ℕ[X][X]) ^ pc r r' b
      = ∏ j, ((if r j ≠ r' j ∧ r j * (if b j then (1 : ℤ) else -1) = 1
                then (C (X : ℕ[X]) : ℕ[X][X]) else 1)
              * (if r j = r' j ∧ r j * (if b j then (1 : ℤ) else -1) = 1
                then (X : ℕ[X][X]) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
    simp [pa, pc, signOf]
  have h2 : ∀ j, (∑ c : Bool,
      ((if r j ≠ r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (C (X : ℕ[X]) : ℕ[X][X]) else 1)
              * (if r j = r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (X : ℕ[X][X]) else 1)))
      = if r j ≠ r' j then 1 + C (X : ℕ[X]) else 1 + (X : ℕ[X][X]) := by
    intro j
    by_cases hd : r j = r' j
    · rcases h j with h1 | h1 <;> simp [← hd, h1, add_comm]
    · rcases h j with h1 | h1 <;> rcases h' j with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) hd | simp [h1, h2, add_comm]
  have h3 : (univ.filter fun j : Fin 13 => ¬ r j ≠ r' j).card = 13 - dd r r' := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin 13))) (fun j => r j ≠ r' j)
    simp only [card_univ, Fintype.card_fin] at this
    unfold dd
    omega
  rw [Finset.sum_congr rfl (fun b _ => h1 b)]
  have h4 := Finset.prod_univ_sum (fun _ : Fin 13 => (univ : Finset Bool))
    (fun j c => ((if r j ≠ r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (C (X : ℕ[X]) : ℕ[X][X]) else 1)
              * (if r j = r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (X : ℕ[X][X]) else 1)))
  rw [Fintype.piFinset_univ] at h4
  rw [← h4, Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, h3]
  rfl

lemma coeff_term (p q a c : ℕ) :
    (((C (X : ℕ[X]) : ℕ[X][X]) ^ p * (X : ℕ[X][X]) ^ q).coeff c).coeff a
      = if p = a ∧ q = c then 1 else 0 := by
  rw [← C_pow, coeff_C_mul, coeff_X_pow]
  by_cases h1 : c = q <;> by_cases h2 : a = p <;> simp [h1, h2, coeff_X_pow] <;> omega

/-- The number of words with given `pa` and `pc` counts. -/
lemma card_pa_pc (r r' : Fin 13 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h' : ∀ j, r' j = 1 ∨ r' j = -1) (a c : ℕ) :
    (univ.filter fun b : Fin 13 → Bool => pa r r' b = a ∧ pc r r' b = c).card
      = (dd r r').choose a * (13 - dd r r').choose c := by
  have hg := congrArg (fun p : ℕ[X][X] => (p.coeff c).coeff a) (genfun2 r r' h h')
  simp only [finsetSum_coeff, coeff_term] at hg
  rw [Finset.card_filter, hg]
  have e : (1 + C (X : ℕ[X]) : ℕ[X][X]) = C (1 + X) := by simp
  rw [e, ← C_pow, coeff_C_mul, coeff_one_add_X_pow, ← C_eq_natCast, coeff_mul_C,
    coeff_one_add_X_pow]
  simp

/-- Number of words bad for both of two full rows whose words are at distance `d`. -/
def V (d : ℕ) : ℕ :=
  ∑ a ∈ range 14, ∑ c ∈ range 14,
    if (13 + 7 ≤ 2 * (a + c) ∨ 2 * (a + c) + 7 ≤ 13) ∧
        (13 + 7 ≤ 2 * (d + c - a) ∨ 2 * (d + c - a) + 7 ≤ 13)
    then d.choose a * (13 - d).choose c else 0

lemma card_inter_badSet (r r' : Fin 13 → ℤ) (hr : Tern r) (hr' : Tern r')
    (hf : ∀ j, r j ≠ 0) (hf' : ∀ j, r' j ≠ 0) :
    (badSet r ∩ badSet r').card = V (dd r r') := by
  have hp := pm_of_full r hr hf
  have hp' := pm_of_full r' hr' hf'
  have hmaps : ∀ b ∈ badSet r ∩ badSet r',
      (pa r r' b, pc r r' b) ∈ range 14 ×ˢ range 14 := by
    intro b _
    have := pa_le r r' b
    have := pc_le r r' b
    simp only [mem_product, mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  unfold V
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  have key : ∀ b : Fin 13 → Bool, pa r r' b = a → pc r r' b = c →
      (b ∈ badSet r ∩ badSet r' ↔
        ((13 + 7 ≤ 2 * (a + c) ∨ 2 * (a + c) + 7 ≤ 13) ∧
        (13 + 7 ≤ 2 * (dd r r' + c - a) ∨ 2 * (dd r r' + c - a) + 7 ≤ 13))) := by
    intro b ha hc
    have e1 := plus_eq_pa_add_pc r r' b
    have e2 := plus'_add_pa r r' hp hp' b
    simp only [mem_inter, badSet, mem_filter, mem_univ, true_and, supp_of_full r hf,
      supp_of_full r' hf']
    have e3 : plus r b = a + c := by omega
    have e4 : plus r' b = dd r r' + c - a := by omega
    rw [e3, e4]
  split_ifs with hc
  · rw [← card_pa_pc r r' hp hp' a c]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(key b h.1 h.2).2 hc, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb h
    simp only [Prod.mk.injEq] at h
    exact hc ((key b h.1 h.2).1 hb)

lemma forty_le_V (d : ℕ) (hd : d ≤ 13) : 40 ≤ V d := by
  interval_cases d <;> decide +kernel

/-- **Overlap.** The bad sets of two full rows share at least 40 words. -/
theorem forty_le_card_inter (r r' : Fin 13 → ℤ) (hr : Tern r) (hr' : Tern r')
    (hf : ∀ j, r j ≠ 0) (hf' : ∀ j, r' j ≠ 0) :
    40 ≤ (badSet r ∩ badSet r').card := by
  rw [card_inter_badSet r r' hr hr' hf hf']
  exact forty_le_V _ (dd_le r r')

/-- Two full rows together are bad on at most 1472 words. -/
theorem card_union_le_1472 (r r' : Fin 13 → ℤ) (hr : Tern r) (hr' : Tern r')
    (hf : ∀ j, r j ≠ 0) (hf' : ∀ j, r' j ≠ 0) :
    (badSet r ∪ badSet r').card ≤ 1472 := by
  have h1 := Finset.card_union_add_card_inter (badSet r) (badSet r')
  have h2 := forty_le_card_inter r r' hr hr' hf hf'
  have h3 : (badSet r).card ≤ 756 := by
    rw [card_badSet r hr]; exact W_le_756 _ (supp_le _)
  have h4 : (badSet r').card ≤ 756 := by
    rw [card_badSet r' hr']; exact W_le_756 _ (supp_le _)
  omega

/-- An even number `2 k` of full rows are together bad on at most `1472 k` words. -/
lemma card_biUnion_pairs (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A) :
    ∀ (k : ℕ) (S : Finset (Fin 13)), S.card = 2 * k → (∀ i ∈ S, ∀ j, A i j ≠ 0) →
      (S.biUnion fun i => badSet (A i)).card ≤ 1472 * k := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this]
  | succ k ih =>
    intro S hS hfull
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hc1 : (S.erase x).card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
    have hc2 : ((S.erase x).erase y).card = 2 * k := by
      rw [Finset.card_erase_of_mem hy]; omega
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy
    have hsub : (S.biUnion fun i => badSet (A i)) ⊆
        (badSet (A x) ∪ badSet (A y)) ∪
          (((S.erase x).erase y).biUnion fun i => badSet (A i)) := by
      intro b hb
      obtain ⟨i, hi, hbi⟩ := mem_biUnion.1 hb
      by_cases h1 : i = x
      · subst h1; exact mem_union_left _ (mem_union_left _ hbi)
      by_cases h2 : i = y
      · subst h2; exact mem_union_left _ (mem_union_right _ hbi)
      exact mem_union_right _ (mem_biUnion.2
        ⟨i, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hi⟩⟩, hbi⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (badSet (A x) ∪ badSet (A y))
      (((S.erase x).erase y).biUnion fun i => badSet (A i))
    have h3 := card_union_le_1472 (A x) (A y) (hA x) (hA y) (hfull x hx) (hfull y hyS)
    have h4 := ih ((S.erase x).erase y) hc2 (fun i hi =>
      hfull i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
    omega

theorem at_most_six_full (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    [DecidablePred fun i => ∀ j, A i j ≠ 0]
    (hfew : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 6) :
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6 := by
  by_cases h5 : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 5
  · exact at_most_five_full A hA h5
  have h6 : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card = 2 * 3 := by omega
  by_contra hno
  have hcover : (univ : Finset (Fin 13 → Bool)) ⊆
      ((univ.filter fun i => ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i)) ∪
        ((univ.filter fun i => ¬ ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i)) := by
    intro b _
    by_contra hb
    apply hno
    refine ⟨signOf b, signOf_isSigning b, fun i => ?_⟩
    apply abs_le_six_of_not_bad (A i) (hA i) b
    intro hbi
    apply hb
    by_cases hf : ∀ j, A i j ≠ 0
    · exact mem_union_left _ (mem_biUnion.2 ⟨i, by simp [hf], hbi⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, by simp [hf], hbi⟩)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le
    ((univ.filter fun i => ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i))
    ((univ.filter fun i => ¬ ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i))
  have h3 := card_biUnion_pairs A hA 3 _ h6 (fun i hi => (Finset.mem_filter.1 hi).2)
  have h4 : ((univ.filter fun i => ¬ ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i)).card
      ≤ ∑ i ∈ univ.filter fun i => ¬ ∀ j, A i j ≠ 0, (badSet (A i)).card :=
    Finset.card_biUnion_le
  have h7 : ∑ i ∈ univ.filter fun i => ¬ ∀ j, A i j ≠ 0, (badSet (A i)).card
      ≤ ∑ _i ∈ univ.filter fun i => ¬ ∀ j, A i j ≠ 0, 536 := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hf := (Finset.mem_filter.1 hi).2
    push Not at hf
    obtain ⟨j, hj⟩ := hf
    rw [card_badSet (A i) (hA i)]
    exact W_le_536 _ (supp_le_of_zero (A i) j hj)
  have h8 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun i => ∀ j, A i j ≠ 0)
  simp only [card_univ, Fintype.card_fin] at h8
  simp only [Finset.sum_const, smul_eq_mul] at h7
  have h9 : (univ : Finset (Fin 13 → Bool)).card = 8192 := by
    simp
  omega

end Spencer13
