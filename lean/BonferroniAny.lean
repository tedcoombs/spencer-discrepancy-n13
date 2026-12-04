import Mathlib
import SevenFull

/-!
# Third Bonferroni inequality with no bound on the number of sets

`Spencer13.bonferroni` in `SevenFull.lean` carries the hypothesis `F.card ≤ 7`, an artefact of
proving the pointwise inequality by cases.  Here the pointwise inequality is proved for every
natural number by Pascal's rule, which removes the hypothesis.
-/

namespace Spencer13

open Finset

/-- Pointwise form: `C(m,2) + 1 ≤ m + C(m,3)` for every positive `m`. -/
lemma choose_two_succ_le (m : ℕ) :
    (m + 1).choose 2 + 1 ≤ (m + 1) + (m + 1).choose 3 := by
  induction m with
  | zero => decide
  | succ n ih =>
    have h2 : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
      Nat.choose_succ_succ (n + 1) 1
    have h3 : (n + 1 + 1).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 :=
      Nat.choose_succ_succ (n + 1) 2
    have h1 : (n + 1).choose 1 = n + 1 := Nat.choose_one_right (n + 1)
    omega

/-- Third Bonferroni inequality for any family of sets. -/
theorem bonferroni_any (B : Fin 13 → Finset (Fin 13 → Bool)) (F : Finset (Fin 13)) :
    (F.biUnion B).card + ∑ T ∈ F.powersetCard 2, (cap B T).card
      ≤ ∑ T ∈ F.powersetCard 1, (cap B T).card + ∑ T ∈ F.powersetCard 3, (cap B T).card := by
  rw [← sum_choose, ← sum_choose, ← sum_choose]
  have h0 : (F.biUnion B).card = ∑ b : Fin 13 → Bool, if b ∈ F.biUnion B then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp
  rw [h0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun b _ => ?_)
  have hpos : b ∈ F.biUnion B → 0 < (F.filter fun i => b ∈ B i).card := by
    intro hb
    obtain ⟨i, hi, hbi⟩ := mem_biUnion.1 hb
    exact card_pos.2 ⟨i, mem_filter.2 ⟨hi, hbi⟩⟩
  generalize (F.filter fun i => b ∈ B i).card = m at hpos
  rw [Nat.choose_one_right]
  rcases m with _ | n
  · split_ifs with hb
    · exact absurd (hpos hb) (lt_irrefl 0)
    · simp
  · have := choose_two_succ_le n
    split_ifs with hb <;> omega

end Spencer13
