import BonferroniAny

namespace Spencer13

open Finset

theorem light_budget_any (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) 
    (hsmall : ∀ c ∈ F, ∀ p ∈ F, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136) :
    (F.biUnion fun i => badSet (A i)).card + 40 * Nat.choose F.card 2 ≤ 756 * F.card + 2 * Nat.choose F.card 3 := by
  have hpm : ∀ i ∈ F, PM (A i) := fun i hi => pm_of_full (A i) (hA i) (hfull i hi)
  have hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      (5 ≤ dd (A x) (A y) ∧ dd (A x) (A y) ≤ 8) ∧
        (badSet (A x) ∩ badSet (A y)).card = 40 := by
    intro x hx y hy hxy
    have h := hsmall y hy x hx hxy
    have e := card_inter_badSet (A x) (A y) (hA x) (hA y) (hfull x hx) (hfull y hy)
    rw [e] at h ⊢
    have := V_small _ (dd_le (A x) (A y)) h
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  have hb := bonferroni_any (fun i => badSet (A i)) F
  have h1 : ∑ T ∈ F.powersetCard 1, (cap (fun i => badSet (A i)) T).card
      ≤ (F.powersetCard 1).card • 756 := by
    refine Finset.sum_le_card_nsmul _ _ _ (fun T hT => ?_)
    obtain ⟨hTF, hT1⟩ := mem_powersetCard.1 hT
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hT1
    refine (Finset.card_le_card ?_).trans (card_badSet_full_le (A i) (hA i))
    intro b hb
    simp only [cap, mem_filter, mem_univ, true_and] at hb
    exact hb i (mem_singleton_self i)
  have h3 : ∑ T ∈ F.powersetCard 3, (cap (fun i => badSet (A i)) T).card
      ≤ (F.powersetCard 3).card • 2 := by
    refine Finset.sum_le_card_nsmul _ _ _ (fun T hT => ?_)
    obtain ⟨hTF, hT3⟩ := mem_powersetCard.1 hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hT3
    have hx : x ∈ F := hTF (by simp)
    have hy : y ∈ F := hTF (by simp)
    have hz : z ∈ F := hTF (by simp)
    refine (Finset.card_le_card ?_).trans
      (card_inter3_le_two (A x) (A y) (A z) (hpm x hx) (hpm y hy) (hpm z hz)
        (hpair x hx y hy hxy).1 (hpair x hx z hz hxz).1 (hpair y hy z hz hyz).1)
    intro b hb
    simp only [cap, mem_filter, mem_univ, true_and] at hb
    simp only [mem_inter]
    exact ⟨⟨hb x (by simp), hb y (by simp)⟩, hb z (by simp)⟩
  have h2 : (F.powersetCard 2).card • 40
      ≤ ∑ T ∈ F.powersetCard 2, (cap (fun i => badSet (A i)) T).card := by
    refine Finset.card_nsmul_le_sum _ _ _ (fun T hT => ?_)
    obtain ⟨hTF, hT2⟩ := mem_powersetCard.1 hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hT2
    have hx : x ∈ F := hTF (by simp)
    have hy : y ∈ F := hTF (by simp)
    rw [← (hpair x hx y hy hxy).2]
    refine Finset.card_le_card ?_
    intro b hb
    simp only [mem_inter] at hb
    simp only [cap, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rintro i (rfl | rfl)
    · exact hb.1
    · exact hb.2
  simp only [Finset.card_powersetCard] at h1 h2 h3
  simp only [Nat.choose_one_right, smul_eq_mul] at h1 h2 h3
  omega

end Spencer13
