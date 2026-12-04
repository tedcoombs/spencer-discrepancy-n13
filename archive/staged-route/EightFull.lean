import Mathlib
import Challenge
import Solution
import Counting
import SixFull
import SevenFull

/-!
# Order 13, ternary Spencer discrepancy: at most eight full rows

`at_most_eight_full`: a ternary 13 × 13 matrix with at most eight rows free of zeros has a
signing with all absolute row sums at most 6.

Eight full rows. Call two of them light when they share fewer than 136 bad words. Take a
largest set `L` of pairwise light full rows.

* If `L` has at least six rows, six of them are bad on at most 3976 words together (third
  Bonferroni inequality, `card_biUnion_light_six`), and each of the other two full rows adds
  at most 716 (`grow` with 40): at most 5408.
* Otherwise `L` has at most five rows, and each of the at least three full rows outside `L`
  shares at least 136 bad words with some row of `L`, since `L` cannot be enlarged. Building
  `L` row by row saves 40 per row after the first, and each outside row then saves 136
  (`grow` twice): at most 5480.
-/

namespace Spencer13

open Finset

/-- Adding the sets `B x`, `x ∈ T`, to the union over `S`, when each `B x` shares at least
`m` words with some `B j`, `j ∈ S`. -/
lemma grow (B : Fin 13 → Finset (Fin 13 → Bool)) (S T : Finset (Fin 13)) (m : ℕ)
    (h : ∀ x ∈ T, ∃ j ∈ S, m ≤ (B x ∩ B j).card) :
    ((S ∪ T).biUnion B).card + m * T.card ≤ (S.biUnion B).card + ∑ x ∈ T, (B x).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ih' := ih (fun x hx => h x (mem_insert_of_mem hx))
    obtain ⟨j, hj, hm⟩ := h a (mem_insert_self a T)
    have e : (S ∪ insert a T).biUnion B = B a ∪ (S ∪ T).biUnion B := by
      rw [Finset.union_insert, Finset.biUnion_insert]
    have hsub : B a ∩ B j ⊆ B a ∩ (S ∪ T).biUnion B :=
      Finset.inter_subset_inter (Finset.Subset.refl _)
        (Finset.subset_biUnion_of_mem B (mem_union_left _ hj))
    have h1 := Finset.card_union_add_card_inter (B a) ((S ∪ T).biUnion B)
    have h2 := Finset.card_le_card hsub
    rw [e, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_succ]
    omega

/-- Six full rows, every two of which share fewer than 136 bad words, are together bad on
at most 3976 words. -/
theorem card_biUnion_light_six (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 6)
    (hsmall : ∀ c ∈ F, ∀ p ∈ F, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136) :
    (F.biUnion fun i => badSet (A i)).card ≤ 3976 := by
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
  rw [Finset.card_powersetCard, hcard] at h1 h2 h3
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  simp only [smul_eq_mul] at h1 h2 h3
  omega

/-- **Light case.** Eight full rows, six of which pairwise share fewer than 136 bad words,
are together bad on at most 5408 words. -/
theorem card_biUnion_eight_light (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 8)
    (L : Finset (Fin 13)) (hLF : L ⊆ F) (hL : L.card = 6)
    (hsmall : ∀ c ∈ L, ∀ p ∈ L, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136) :
    (F.biUnion fun i => badSet (A i)).card ≤ 5408 := by
  have h1 := card_biUnion_light_six A hA L (fun i hi => hfull i (hLF hi)) hL hsmall
  obtain ⟨a, ha⟩ : L.Nonempty := card_pos.1 (by omega)
  have h2 := grow (fun i => badSet (A i)) L (F \ L) 40 (fun x hx =>
    ⟨a, ha, forty_le_card_inter (A x) (A a) (hA x) (hA a)
      (hfull x (mem_sdiff.1 hx).1) (hfull a (hLF ha))⟩)
  have h3 : ∑ x ∈ F \ L, (badSet (A x)).card ≤ (F \ L).card • 756 :=
    Finset.sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le (A i) (hA i))
  have h4 : (F \ L).card = 2 := by
    rw [Finset.card_sdiff_of_subset hLF]
    omega
  rw [Finset.union_sdiff_of_subset hLF] at h2
  rw [h4] at h2 h3
  simp only [smul_eq_mul] at h3
  omega

/-- **Heavy case.** Eight full rows with a set `L` of at most five of them such that every
other one shares at least 136 bad words with some row of `L`: together bad on at most 5480
words. -/
theorem card_biUnion_eight_heavy (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 8)
    (L : Finset (Fin 13)) (hLF : L ⊆ F) (hL : L.card ≤ 5)
    (hheavy : ∀ x ∈ F \ L, ∃ j ∈ L, 136 ≤ (badSet (A x) ∩ badSet (A j)).card) :
    (F.biUnion fun i => badSet (A i)).card ≤ 5480 := by
  have hne : (F \ L).Nonempty := by
    apply card_pos.1
    rw [Finset.card_sdiff_of_subset hLF]
    omega
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨a, ha, -⟩ := hheavy x0 hx0
  have h1 := grow (fun i => badSet (A i)) {a} (L.erase a) 40 (fun x hx =>
    ⟨a, mem_singleton_self a, forty_le_card_inter (A x) (A a) (hA x) (hA a)
      (hfull x (hLF (mem_of_mem_erase hx))) (hfull a (hLF ha))⟩)
  have e1 : {a} ∪ L.erase a = L := by
    ext y
    simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · rintro (rfl | h)
      · exact ha
      · exact h.2
    · intro hy
      by_cases hya : y = a
      · exact Or.inl hya
      · exact Or.inr ⟨hya, hy⟩
  rw [e1, Finset.singleton_biUnion] at h1
  have h2 := grow (fun i => badSet (A i)) L (F \ L) 136 hheavy
  rw [Finset.union_sdiff_of_subset hLF] at h2
  have h3 : ∑ x ∈ F \ L, (badSet (A x)).card ≤ (F \ L).card • 756 :=
    Finset.sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le (A i) (hA i))
  have h4 : ∑ x ∈ L.erase a, (badSet (A x)).card ≤ (L.erase a).card • 756 :=
    Finset.sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le (A i) (hA i))
  have h5 := card_badSet_full_le (A a) (hA a)
  have h6 : (F \ L).card + L.card = 8 := by
    rw [Finset.card_sdiff_of_subset hLF]
    have := Finset.card_le_card hLF
    omega
  have h7 : (L.erase a).card + 1 = L.card := Finset.card_erase_add_one ha
  simp only [smul_eq_mul] at h3 h4
  generalize (F \ L).card = t at *
  generalize (L.erase a).card = l at *
  omega

/-- **Dichotomy.** Among eight full rows, either six pairwise share fewer than 136 bad
words, or there is a set `L` of at most five such that every other row shares at least 136
bad words with some row of `L`. Either way they are together bad on at most 5480 words. -/
theorem card_biUnion_eight_le (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 8) :
    (F.biUnion fun i => badSet (A i)).card ≤ 5480 := by
  classical
  let Light : Finset (Fin 13) → Prop := fun L =>
    ∀ c ∈ L, ∀ p ∈ L, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136
  have hne : (F.powerset.filter Light).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset F, fun c hc => absurd hc (notMem_empty c)⟩⟩
  obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hLF', hLight⟩ := mem_filter.1 hLmem
  have hLF : L ⊆ F := mem_powerset.1 hLF'
  by_cases h6 : 6 ≤ L.card
  · obtain ⟨L', hL'L, hL'⟩ := Finset.exists_subset_card_eq h6
    have := card_biUnion_eight_light A hA F hfull hcard L' (hL'L.trans hLF) hL'
      (fun c hc p hp hpc => hLight c (hL'L hc) p (hL'L hp) hpc)
    omega
  · refine card_biUnion_eight_heavy A hA F hfull hcard L hLF (by omega) ?_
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

theorem at_most_eight_full (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    [DecidablePred fun i => ∀ j, A i j ≠ 0]
    (hfew : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 8) :
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6 := by
  by_cases h7 : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 7
  · exact at_most_seven_full A hA h7
  have h8' : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card = 8 := by omega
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
  have h3 := card_biUnion_eight_le A hA _ (fun i hi => (Finset.mem_filter.1 hi).2) h8'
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
