import EightFull

namespace Spencer13

open Finset

theorem nine_light_budget (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card ≤ 7)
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
  have hb := bonferroni (fun i => badSet (A i)) F (by omega)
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

theorem card_biUnion_nine_le (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 9) :
    (F.biUnion fun i => badSet (A i)).card ≤ 5954 := by
  classical
  let Light : Finset (Fin 13) → Prop := fun L =>
    ∀ c ∈ L, ∀ p ∈ L, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136
  have hne : (F.powerset.filter Light).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset F, fun c hc => absurd hc (notMem_empty c)⟩⟩
  obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hLF', hLight⟩ := mem_filter.1 hLmem
  have hLF : L ⊆ F := mem_powerset.1 hLF'
  have append (S : Finset (Fin 13)) (hSF : S ⊆ F) (m : ℕ)
      (hm : ∀ x ∈ F \ S, ∃ j ∈ S, m ≤ (badSet (A x) ∩ badSet (A j)).card) :
      (F.biUnion fun i => badSet (A i)).card + m * (F \ S).card ≤
        (S.biUnion fun i => badSet (A i)).card + 756 * (F \ S).card := by
    have h := grow (fun i => badSet (A i)) S (F \ S) m hm
    rw [Finset.union_sdiff_of_subset hSF] at h
    have hs : ∑ x ∈ F \ S, (badSet (A x)).card ≤ (F \ S).card • 756 :=
      Finset.sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le (A i) (hA i))
    rw [smul_eq_mul, Nat.mul_comm] at hs
    omega
  by_cases h7 : 7 ≤ L.card
  · obtain ⟨S, hSL, hS⟩ := Finset.exists_subset_card_eq h7
    have hSF := hSL.trans hLF
    have hb := nine_light_budget A hA S (fun i hi => hfull i (hSF hi)) (by omega)
      (fun c hc q hq hn => hLight c (hSL hc) q (hSL hq) hn)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    have hg := append S hSF 40 (fun x hx =>
      ⟨j, hj, forty_le_card_inter (A x) (A j) (hA x) (hA j)
        (hfull x (mem_sdiff.1 hx).1) (hfull j (hSF hj))⟩)
    rw [Finset.card_sdiff_of_subset hSF, hcard, hS] at hg
    rw [hS] at hb
    have h72 : Nat.choose 7 2 = 21 := by decide
    have h73 : Nat.choose 7 3 = 35 := by decide
    rw [h72, h73] at hb
    omega
  · have hheavy : ∀ x ∈ F \ L, ∃ j ∈ L, 136 ≤ (badSet (A x) ∩ badSet (A j)).card := by
      intro x hx
      obtain ⟨hxF, hxL⟩ := mem_sdiff.1 hx
      by_contra hno
      push Not at hno
      have hbig : Light (insert x L) := by
        intro c hc p hp hpc
        rcases mem_insert.1 hc with rfl | hc' <;> rcases mem_insert.1 hp with rfl | hp'
        · exact absurd rfl hpc
        · rw [Finset.inter_comm]
          exact hno p hp'
        · exact hno c hc'
        · exact hLight c hc' p hp' hpc
      have hmem : insert x L ∈ F.powerset.filter Light :=
        mem_filter.2 ⟨mem_powerset.2 (insert_subset hxF hLF), hbig⟩
      have := hLmax _ hmem
      rw [Finset.card_insert_of_notMem hxL] at this
      omega
    have hb := nine_light_budget A hA L (fun i hi => hfull i (hLF hi)) (by omega) hLight
    have hg := append L hLF 136 hheavy
    rw [Finset.card_sdiff_of_subset hLF, hcard] at hg
    have hpos : 0 < L.card := by
      have hs : (F \ L).Nonempty := by
        apply Finset.card_pos.1
        rw [Finset.card_sdiff_of_subset hLF, hcard]
        omega
      obtain ⟨x, hx⟩ := hs
      obtain ⟨j, hj, _⟩ := hheavy x hx
      exact Finset.card_pos.2 ⟨j, hj⟩
    generalize hk : L.card = k at hb hg h7 hpos
    interval_cases k <;> norm_num [Nat.choose] at hb hg ⊢ <;> omega

theorem at_most_nine_full (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    [DecidablePred fun i => ∀ j, A i j ≠ 0]
    (hfew : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 9) :
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6 := by
  by_cases h7 : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 8
  · exact at_most_eight_full A hA h7
  have h8' : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card = 9 := by omega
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
  have h3 := card_biUnion_nine_le A hA _ (fun i hi => (Finset.mem_filter.1 hi).2) h8'
  have h4 : ((univ.filter fun i => ¬ ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i)).card
      ≤ ∑ i ∈ univ.filter fun i => ¬ ∀ j, A i j ≠ 0, (badSet (A i)).card :=
    Finset.card_biUnion_le
  have h5 : ∑ i ∈ univ.filter fun i => ¬ ∀ j, A i j ≠ 0, (badSet (A i)).card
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
  simp only [Finset.sum_const, smul_eq_mul] at h5
  have h9 : (univ : Finset (Fin 13 → Bool)).card = 8192 := by
    simp
  omega

end Spencer13

#print axioms Spencer13.at_most_nine_full

#print axioms Spencer13.card_biUnion_nine_le
