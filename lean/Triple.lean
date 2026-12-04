import Mathlib
import SevenFull

/-!
# Order 13, ternary Spencer discrepancy: the bad words shared by three full rows

For three `±1` rows the columns fall into four classes, by whether the second row and the
third row agree with the first. The number of words bad for all three rows is a sum of
products of four binomial coefficients depending only on the four class sizes
(`card_inter3`). Two numerical consequences (`card_inter3_le_eight`,
`card_inter3_le_fortyfour`) and the two overlap bounds they give
(`overlap_pair_ge_168`, `overlap_pair_ge_228`).
-/

namespace Spencer13

open Finset

/-! ### Counting sets of columns by their trace on each class -/

/-- Sets of columns with a prescribed number of members in every class. -/
lemma card_classes {ι : Type*} [Fintype ι] [DecidableEq ι] (cls : Fin 13 → ι) (a : ι → ℕ) :
    (univ.filter fun D : Finset (Fin 13) =>
        ∀ c, (D.filter fun j => cls j = c).card = a c).card
      = ∏ c, ((univ.filter fun j => cls j = c).card).choose (a c) := by
  have h : ∏ c, ((univ.filter fun j => cls j = c).card).choose (a c)
      = (Fintype.piFinset fun c =>
          powersetCard (a c) (univ.filter fun j => cls j = c)).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl (fun c _ => (Finset.card_powersetCard _ _).symm)
  rw [h]
  have hback : ∀ f ∈ Fintype.piFinset (fun c =>
      powersetCard (a c) (univ.filter fun j => cls j = c)),
      ∀ c, ((univ.biUnion f).filter fun j => cls j = c) = f c := by
    intro f hf c
    rw [Fintype.mem_piFinset] at hf
    ext j
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨c', hj⟩, hc⟩
      have h1 := (mem_powersetCard.1 (hf c')).1 hj
      simp only [mem_filter, mem_univ, true_and] at h1
      rw [← hc, h1]
      exact hj
    · intro hj
      have h1 := (mem_powersetCard.1 (hf c)).1 hj
      simp only [mem_filter, mem_univ, true_and] at h1
      exact ⟨⟨c, hj⟩, h1⟩
  refine Finset.card_bij' (fun D _ c => D.filter fun j => cls j = c)
    (fun f _ => univ.biUnion f) ?_ ?_ ?_ ?_
  · intro D hD
    simp only [mem_filter, mem_univ, true_and] at hD
    rw [Fintype.mem_piFinset]
    intro c
    exact mem_powersetCard.2 ⟨Finset.filter_subset_filter _ (subset_univ D), hD c⟩
  · intro f hf
    simp only [mem_filter, mem_univ, true_and]
    intro c
    rw [hback f hf c]
    exact (mem_powersetCard.1 (Fintype.mem_piFinset.1 hf c)).2
  · intro D _
    ext j
    simp
  · intro f hf
    funext c
    exact hback f hf c

/-- For a `±1` row, a word is determined by the set of columns where it disagrees. -/
lemma card_far_filter (r : Fin 13 → ℤ) (hr : PM r) (P : Finset (Fin 13) → Prop)
    [DecidablePred P] :
    (univ.filter fun b : Fin 13 → Bool => P (far r b)).card = (univ.filter P).card := by
  have hinv : ∀ D : Finset (Fin 13),
      far r (fun j => decide (¬ (j ∈ D ↔ r j = 1))) = D := by
    intro D
    ext j
    simp only [far, signOf]
    rcases hr j with h | h <;> by_cases hj : j ∈ D <;> simp [h, hj]
  refine Finset.card_bij' (fun b _ => far r b)
    (fun D _ => fun j => decide (¬ (j ∈ D ↔ r j = 1))) ?_ ?_ ?_ ?_
  · intro b hb
    simpa using hb
  · intro D hD
    simp only [mem_filter, mem_univ, true_and] at hD ⊢
    rw [hinv D]
    exact hD
  · intro b _
    funext j
    simp only [far, mem_filter, mem_univ, true_and]
    rcases hr j with h | h <;> cases hb : b j <;> simp [signOf, h, hb]
  · intro D _
    exact hinv D

/-! ### The four classes of columns of three `±1` rows -/

/-- Class of a column: does the second row differ from the first, does the third. -/
def cls (r1 r2 r3 : Fin 13 → ℤ) (j : Fin 13) : Bool × Bool :=
  (decide (r2 j ≠ r1 j), decide (r3 j ≠ r1 j))

/-- Size of a class. -/
def nn (r1 r2 r3 : Fin 13 → ℤ) (c : Bool × Bool) : ℕ :=
  (univ.filter fun j => cls r1 r2 r3 j = c).card

/-- Number of columns of a class where the word disagrees with the first row. -/
def aa (r1 r2 r3 : Fin 13 → ℤ) (b : Fin 13 → Bool) (c : Bool × Bool) : ℕ :=
  ((far r1 b).filter fun j => cls r1 r2 r3 j = c).card

lemma aa_le (r1 r2 r3 : Fin 13 → ℤ) (b : Fin 13 → Bool) (c : Bool × Bool) :
    aa r1 r2 r3 b c ≤ nn r1 r2 r3 c :=
  Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))

lemma nn_sum (r1 r2 r3 : Fin 13 → ℤ) :
    nn r1 r2 r3 (false, false) + nn r1 r2 r3 (false, true) + nn r1 r2 r3 (true, false)
      + nn r1 r2 r3 (true, true) = 13 := by
  have h : (univ : Finset (Fin 13)).card = 13 := by simp
  rw [← h, Finset.card_eq_sum_ones]
  simp only [nn, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h2 : r2 j = r1 j <;> by_cases h3 : r3 j = r1 j <;> simp [cls, h2, h3]

lemma dd12_eq (r1 r2 r3 : Fin 13 → ℤ) :
    dd r1 r2 = nn r1 r2 r3 (true, false) + nn r1 r2 r3 (true, true) := by
  simp only [dd, nn, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e2 : (r1 j = r2 j) = (r2 j = r1 j) := propext eq_comm
  by_cases h2 : r2 j = r1 j <;> by_cases h3 : r3 j = r1 j <;>
    simp [cls, h2, h3, e2]

lemma dd13_eq (r1 r2 r3 : Fin 13 → ℤ) :
    dd r1 r3 = nn r1 r2 r3 (false, true) + nn r1 r2 r3 (true, true) := by
  simp only [dd, nn, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e3 : (r1 j = r3 j) = (r3 j = r1 j) := propext eq_comm
  by_cases h2 : r2 j = r1 j <;> by_cases h3 : r3 j = r1 j <;>
    simp [cls, h2, h3, e3]

lemma dd23_eq (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3) :
    dd r2 r3 = nn r1 r2 r3 (false, true) + nn r1 r2 r3 (true, false) := by
  simp only [dd, nn, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases p1 j with h1 | h1 <;> rcases p2 j with h2 | h2 <;> rcases p3 j with h3 | h3 <;>
    simp [cls, h1, h2, h3]

lemma far1_eq (r1 r2 r3 : Fin 13 → ℤ) (b : Fin 13 → Bool) :
    (far r1 b).card = aa r1 r2 r3 b (false, false) + aa r1 r2 r3 b (false, true)
      + aa r1 r2 r3 b (true, false) + aa r1 r2 r3 b (true, true) := by
  simp only [aa, far, Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h2 : r2 j = r1 j <;> by_cases h3 : r3 j = r1 j <;>
    by_cases hb : r1 j * signOf b j = 1 <;> simp [cls, h2, h3, hb]

lemma far2_eq (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3)
    (b : Fin 13 → Bool) :
    (far r2 b).card + aa r1 r2 r3 b (true, false) + aa r1 r2 r3 b (true, true)
      = aa r1 r2 r3 b (false, false) + aa r1 r2 r3 b (false, true)
        + nn r1 r2 r3 (true, false) + nn r1 r2 r3 (true, true) := by
  simp only [aa, nn, far, Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases p1 j with h1 | h1 <;> rcases p2 j with h2 | h2 <;> rcases p3 j with h3 | h3 <;>
    cases hb : b j <;> simp [cls, signOf, h1, h2, h3, hb]

lemma far3_eq (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3)
    (b : Fin 13 → Bool) :
    (far r3 b).card + aa r1 r2 r3 b (false, true) + aa r1 r2 r3 b (true, true)
      = aa r1 r2 r3 b (false, false) + aa r1 r2 r3 b (true, false)
        + nn r1 r2 r3 (false, true) + nn r1 r2 r3 (true, true) := by
  simp only [aa, nn, far, Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases p1 j with h1 | h1 <;> rcases p2 j with h2 | h2 <;> rcases p3 j with h3 | h3 <;>
    cases hb : b j <;> simp [cls, signOf, h1, h2, h3, hb]

/-- For a `±1` row, a word is bad exactly when it disagrees in at most 3 or at least 10
columns. -/
lemma mem_badSet_iff_far (r : Fin 13 → ℤ) (hr : PM r) (b : Fin 13 → Bool) :
    b ∈ badSet r ↔ (far r b).card ≤ 3 ∨ 10 ≤ (far r b).card := by
  have h1 := plus_add_far r b
  rw [mem_badSet_iff r hr b, far_neg_card r hr b]
  omega

/-- **Four-class count.** The number of words with given numbers of disagreements with the
first row in each of the four classes. -/
lemma card_aa4 (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (a b c d : ℕ) :
    (univ.filter fun w : Fin 13 → Bool =>
        aa r1 r2 r3 w (false, false) = a ∧ aa r1 r2 r3 w (false, true) = b ∧
        aa r1 r2 r3 w (true, false) = c ∧ aa r1 r2 r3 w (true, true) = d).card
      = (nn r1 r2 r3 (false, false)).choose a * (nn r1 r2 r3 (false, true)).choose b
        * (nn r1 r2 r3 (true, false)).choose c * (nn r1 r2 r3 (true, true)).choose d := by
  let av : Bool × Bool → ℕ := fun x =>
    if x.1 then (if x.2 then d else c) else (if x.2 then b else a)
  have h1 := (card_far_filter r1 p1 (fun D : Finset (Fin 13) =>
      ∀ x, (D.filter fun j => cls r1 r2 r3 j = x).card = av x)).trans
    (card_classes (cls r1 r2 r3) av)
  have h2 : (univ.filter fun w : Fin 13 → Bool =>
        aa r1 r2 r3 w (false, false) = a ∧ aa r1 r2 r3 w (false, true) = b ∧
        aa r1 r2 r3 w (true, false) = c ∧ aa r1 r2 r3 w (true, true) = d)
      = univ.filter fun w : Fin 13 → Bool =>
        ∀ x, ((far r1 w).filter fun j => cls r1 r2 r3 j = x).card = av x := by
    refine Finset.filter_congr (fun w _ => ?_)
    simp only [aa]
    constructor
    · rintro ⟨ha, hb, hc, hd⟩ ⟨x, y⟩
      cases x <;> cases y <;> simp [av, ha, hb, hc, hd]
    · intro h
      exact ⟨by simpa [av] using h (false, false), by simpa [av] using h (false, true),
        by simpa [av] using h (true, false), by simpa [av] using h (true, true)⟩
  rw [h2, h1, Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  simp only [av, nn]
  simp only [if_true, if_false, Bool.false_eq_true]
  ring

/-- Number of words bad for three `±1` rows with class sizes `n0` (both agree with the first
row), `n1` (only the third differs), `n2` (only the second differs), `n3` (both differ). -/
def T3 (n0 n1 n2 n3 : ℕ) : ℕ :=
  ∑ a ∈ range (n0 + 1), ∑ b ∈ range (n1 + 1), ∑ c ∈ range (n2 + 1), ∑ d ∈ range (n3 + 1),
    if (a + b + c + d ≤ 3 ∨ 10 ≤ a + b + c + d) ∧
        (a + b + (n2 - c) + (n3 - d) ≤ 3 ∨ 10 ≤ a + b + (n2 - c) + (n3 - d)) ∧
        (a + (n1 - b) + c + (n3 - d) ≤ 3 ∨ 10 ≤ a + (n1 - b) + c + (n3 - d))
    then n0.choose a * n1.choose b * n2.choose c * n3.choose d else 0

/-- **Triple overlap, exact.** The number of words bad for three `±1` rows depends only on
the four class sizes. -/
theorem card_inter3 (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3) :
    (badSet r1 ∩ badSet r2 ∩ badSet r3).card
      = T3 (nn r1 r2 r3 (false, false)) (nn r1 r2 r3 (false, true))
          (nn r1 r2 r3 (true, false)) (nn r1 r2 r3 (true, true)) := by
  have hmaps : ∀ w ∈ badSet r1 ∩ badSet r2 ∩ badSet r3,
      (aa r1 r2 r3 w (false, false), aa r1 r2 r3 w (false, true),
        aa r1 r2 r3 w (true, false), aa r1 r2 r3 w (true, true))
      ∈ range (nn r1 r2 r3 (false, false) + 1) ×ˢ (range (nn r1 r2 r3 (false, true) + 1) ×ˢ
        (range (nn r1 r2 r3 (true, false) + 1) ×ˢ range (nn r1 r2 r3 (true, true) + 1))) := by
    intro w _
    simp only [mem_product, mem_range]
    exact ⟨Nat.lt_succ_of_le (aa_le _ _ _ _ _), Nat.lt_succ_of_le (aa_le _ _ _ _ _),
      Nat.lt_succ_of_le (aa_le _ _ _ _ _), Nat.lt_succ_of_le (aa_le _ _ _ _ _)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  unfold T3
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  have key : ∀ w : Fin 13 → Bool,
      aa r1 r2 r3 w (false, false) = a → aa r1 r2 r3 w (false, true) = b →
      aa r1 r2 r3 w (true, false) = c → aa r1 r2 r3 w (true, true) = d →
      (w ∈ badSet r1 ∩ badSet r2 ∩ badSet r3 ↔
        ((a + b + c + d ≤ 3 ∨ 10 ≤ a + b + c + d) ∧
        (a + b + (nn r1 r2 r3 (true, false) - c) + (nn r1 r2 r3 (true, true) - d) ≤ 3 ∨
          10 ≤ a + b + (nn r1 r2 r3 (true, false) - c) + (nn r1 r2 r3 (true, true) - d)) ∧
        (a + (nn r1 r2 r3 (false, true) - b) + c + (nn r1 r2 r3 (true, true) - d) ≤ 3 ∨
          10 ≤ a + (nn r1 r2 r3 (false, true) - b) + c + (nn r1 r2 r3 (true, true) - d)))) := by
    intro w ha hb hc hd
    have e1 := far1_eq r1 r2 r3 w
    have e2 := far2_eq r1 r2 r3 p1 p2 p3 w
    have e3 := far3_eq r1 r2 r3 p1 p2 p3 w
    have l1 := aa_le r1 r2 r3 w (false, true)
    have l2 := aa_le r1 r2 r3 w (true, false)
    have l3 := aa_le r1 r2 r3 w (true, true)
    simp only [mem_inter, mem_badSet_iff_far r1 p1, mem_badSet_iff_far r2 p2,
      mem_badSet_iff_far r3 p3]
    have f1 : (far r1 w).card = a + b + c + d := by omega
    have f2 : (far r2 w).card
        = a + b + (nn r1 r2 r3 (true, false) - c) + (nn r1 r2 r3 (true, true) - d) := by omega
    have f3 : (far r3 w).card
        = a + (nn r1 r2 r3 (false, true) - b) + c + (nn r1 r2 r3 (true, true) - d) := by omega
    rw [f1, f2, f3, and_assoc]
  split_ifs with hc
  · rw [← card_aa4 r1 r2 r3 p1 a b c d]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(key w h.1 h.2.1 h.2.2.1 h.2.2.2).2 hc, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw h
    simp only [Prod.mk.injEq] at h
    exact hc ((key w h.1 h.2.1 h.2.2.1 h.2.2.2).1 hw)

/-! ### The two numerical bounds -/

lemma T3_le_eight : ∀ n1 ∈ range 14, ∀ n2 ∈ range 14, ∀ n3 ∈ range 14,
    (n1 + n2 + n3 ≤ 13 ∧
    (n2 + n3 = 3 ∨ n2 + n3 = 4 ∨ n2 + n3 = 9 ∨ n2 + n3 = 10) ∧
    (5 ≤ n1 + n3 ∧ n1 + n3 ≤ 8) ∧ (5 ≤ n1 + n2 ∧ n1 + n2 ≤ 8)) →
    T3 (13 - (n1 + n2 + n3)) n1 n2 n3 ≤ 8 := by
  decide +kernel

lemma T3_le_fortyfour : ∀ n1 ∈ range 14, ∀ n2 ∈ range 14, ∀ n3 ∈ range 14,
    (n1 + n2 + n3 ≤ 13 ∧
    (n2 + n3 = 3 ∨ n2 + n3 = 4 ∨ n2 + n3 = 9 ∨ n2 + n3 = 10) ∧
    (n1 + n3 = 3 ∨ n1 + n3 = 4 ∨ n1 + n3 = 9 ∨ n1 + n3 = 10) ∧
    (n1 + n2 = 3 ∨ n1 + n2 = 4 ∨ n1 + n2 = 9 ∨ n1 + n2 = 10)) →
    T3 (13 - (n1 + n2 + n3)) n1 n2 n3 ≤ 44 := by
  decide +kernel

/-- **(T1)** One pair of rows at distance `3, 4, 9, 10` and the other two pairs at distance
`5..8`: at most 8 words are bad for all three rows. -/
theorem card_inter3_le_eight (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3)
    (h12 : dd r1 r2 = 3 ∨ dd r1 r2 = 4 ∨ dd r1 r2 = 9 ∨ dd r1 r2 = 10)
    (h13 : 5 ≤ dd r1 r3 ∧ dd r1 r3 ≤ 8) (h23 : 5 ≤ dd r2 r3 ∧ dd r2 r3 ≤ 8) :
    (badSet r1 ∩ badSet r2 ∩ badSet r3).card ≤ 8 := by
  rw [card_inter3 r1 r2 r3 p1 p2 p3]
  have hs := nn_sum r1 r2 r3
  rw [dd12_eq r1 r2 r3] at h12
  rw [dd13_eq r1 r2 r3] at h13
  rw [dd23_eq r1 r2 r3 p1 p2 p3] at h23
  have h0 : nn r1 r2 r3 (false, false) = 13 - (nn r1 r2 r3 (false, true)
      + nn r1 r2 r3 (true, false) + nn r1 r2 r3 (true, true)) := by omega
  rw [h0]
  exact T3_le_eight _ (mem_range.2 (by omega)) _ (mem_range.2 (by omega)) _
    (mem_range.2 (by omega)) ⟨by omega, h12, h13, h23⟩

/-- **(T2)** All three pairs of rows at distance `3, 4, 9, 10`: at most 44 words are bad for
all three rows. -/
theorem card_inter3_le_fortyfour (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2)
    (p3 : PM r3)
    (h12 : dd r1 r2 = 3 ∨ dd r1 r2 = 4 ∨ dd r1 r2 = 9 ∨ dd r1 r2 = 10)
    (h13 : dd r1 r3 = 3 ∨ dd r1 r3 = 4 ∨ dd r1 r3 = 9 ∨ dd r1 r3 = 10)
    (h23 : dd r2 r3 = 3 ∨ dd r2 r3 = 4 ∨ dd r2 r3 = 9 ∨ dd r2 r3 = 10) :
    (badSet r1 ∩ badSet r2 ∩ badSet r3).card ≤ 44 := by
  rw [card_inter3 r1 r2 r3 p1 p2 p3]
  have hs := nn_sum r1 r2 r3
  rw [dd12_eq r1 r2 r3] at h12
  rw [dd13_eq r1 r2 r3] at h13
  rw [dd23_eq r1 r2 r3 p1 p2 p3] at h23
  have h0 : nn r1 r2 r3 (false, false) = 13 - (nn r1 r2 r3 (false, true)
      + nn r1 r2 r3 (true, false) + nn r1 r2 r3 (true, true)) := by omega
  rw [h0]
  exact T3_le_fortyfour _ (mem_range.2 (by omega)) _ (mem_range.2 (by omega)) _
    (mem_range.2 (by omega)) ⟨by omega, h12, h13, h23⟩

/-! ### Consequences for overlaps -/

lemma V_mid (d : ℕ) (hd : d ≤ 13) (h1 : 136 ≤ V d) (h2 : V d < 316) :
    (d = 3 ∨ d = 4 ∨ d = 9 ∨ d = 10) ∧ V d = 136 := by
  interval_cases d <;>
    first
    | exact ⟨by decide, by decide +kernel⟩
    | exact absurd h1 (by decide +kernel)
    | exact absurd h2 (by decide +kernel)

lemma card_inter_pm (x y : Fin 13 → ℤ) (px : PM x) (py : PM y) :
    (badSet x ∩ badSet y).card = V (dd x y) :=
  card_inter_badSet x y px.tern py.tern px.ne_zero py.ne_zero

/-- `x` has a heavy partner `y`; `z` is light with `y`. Then `B_x` meets `B_y ∪ B_z` in at
least 168 words. -/
theorem overlap_pair_ge_168 (x y z : Fin 13 → ℤ) (px : PM x) (py : PM y) (pz : PM z)
    (hxy : 136 ≤ (badSet x ∩ badSet y).card) (hyz : (badSet y ∩ badSet z).card < 136) :
    168 ≤ (badSet x ∩ (badSet y ∪ badSet z)).card := by
  have hU := Finset.card_union_add_card_inter (badSet x ∩ badSet y) (badSet x ∩ badSet z)
  rw [← Finset.inter_union_distrib_left, ← Finset.inter_inter_distrib_left,
    ← Finset.inter_assoc] at hU
  have hsub : (badSet x ∩ badSet y).card ≤ (badSet x ∩ (badSet y ∪ badSet z)).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left subset_union_left)
  have hT : (badSet x ∩ badSet y ∩ badSet z).card ≤ (badSet y ∩ badSet z).card := by
    refine Finset.card_le_card ?_
    intro w hw
    simp only [mem_inter] at hw ⊢
    exact ⟨hw.1.2, hw.2⟩
  have exy := card_inter_pm x y px py
  have exz := card_inter_pm x z px pz
  have eyz := card_inter_pm y z py pz
  rw [eyz] at hyz
  have syz := V_small _ (dd_le y z) hyz
  by_cases hbig : 316 ≤ V (dd x y)
  · omega
  have mxy := V_mid _ (dd_le x y) (by omega) (by omega)
  by_cases hxz : 136 ≤ V (dd x z)
  · omega
  have sxz := V_small _ (dd_le x z) (by omega)
  have h8 := card_inter3_le_eight x y z px py pz mxy.1 ⟨sxz.1, sxz.2.1⟩ ⟨syz.1, syz.2.1⟩
  omega

/-- All three pairs overlap in exactly 136 words. Then `B_z` meets `B_x ∪ B_y` in at least
228 words. -/
theorem overlap_pair_ge_228 (x y z : Fin 13 → ℤ) (px : PM x) (py : PM y) (pz : PM z)
    (hxy : (badSet x ∩ badSet y).card = 136) (hxz : (badSet x ∩ badSet z).card = 136)
    (hyz : (badSet y ∩ badSet z).card = 136) :
    228 ≤ (badSet z ∩ (badSet x ∪ badSet y)).card := by
  have hU := Finset.card_union_add_card_inter (badSet z ∩ badSet x) (badSet z ∩ badSet y)
  rw [← Finset.inter_union_distrib_left] at hU
  have hT : (badSet z ∩ badSet x ∩ (badSet z ∩ badSet y)).card
      ≤ (badSet x ∩ badSet y ∩ badSet z).card := by
    refine Finset.card_le_card ?_
    intro w hw
    simp only [mem_inter] at hw ⊢
    exact ⟨⟨hw.1.2, hw.2.2⟩, hw.1.1⟩
  have c1 : (badSet z ∩ badSet x).card = 136 := by rw [Finset.inter_comm]; exact hxz
  have c2 : (badSet z ∩ badSet y).card = 136 := by rw [Finset.inter_comm]; exact hyz
  have exy := card_inter_pm x y px py
  have exz := card_inter_pm x z px pz
  have eyz := card_inter_pm y z py pz
  have mxy := V_mid _ (dd_le x y) (by omega) (by omega)
  have mxz := V_mid _ (dd_le x z) (by omega) (by omega)
  have myz := V_mid _ (dd_le y z) (by omega) (by omega)
  have h44 := card_inter3_le_fortyfour x y z px py pz mxy.1 mxz.1 myz.1
  omega

end Spencer13
