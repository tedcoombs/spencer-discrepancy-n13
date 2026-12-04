import LightBudget
import Triple

open Finset
namespace Spencer13

/-- Charge each new row only for words outside the entire starting union. -/
lemma grow_against_union (B : Fin 13 → Finset (Fin 13 → Bool))
    (S T : Finset (Fin 13)) (m : ℕ)
    (h : ∀ x ∈ T, m ≤ (B x ∩ S.biUnion B).card) :
    ((S ∪ T).biUnion B).card + m * T.card ≤
      (S.biUnion B).card + ∑ x ∈ T, (B x).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ih' := ih (fun x hx => h x (mem_insert_of_mem hx))
    have hm := h a (mem_insert_self a T)
    have e : (S ∪ insert a T).biUnion B = B a ∪ (S ∪ T).biUnion B := by
      rw [Finset.union_insert, Finset.biUnion_insert]
    have hsub : B a ∩ S.biUnion B ⊆ B a ∩ (S ∪ T).biUnion B := by
      refine Finset.inter_subset_inter (Finset.Subset.refl _) ?_
      intro b hb
      obtain ⟨x, hx, hbx⟩ := mem_biUnion.1 hb
      exact mem_biUnion.2 ⟨x, mem_union_left _ hx, hbx⟩
    have h1 := Finset.card_union_add_card_inter (B a) ((S ∪ T).biUnion B)
    have h2 := Finset.card_le_card hsub
    rw [e, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_succ]
    omega

lemma large_core_budget (n k : ℕ) (hn : 6 ≤ n) (hn' : n ≤ 13)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    756*k + 2*(k.choose 3) + 588*(n-k) + 536*(13-n) ≤ 8191 + 40*(k.choose 2) := by
  interval_cases n <;> interval_cases k <;> decide

set_option maxHeartbeats 2000000 in
theorem large_full_budget (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hn : 6 ≤ F.card) :
    (F.biUnion fun i => badSet (A i)).card + 536 * (13-F.card) ≤ 8191 := by
  classical
  let B := fun i : Fin 13 => badSet (A i)
  have hn' : F.card ≤ 13 := by simpa using F.card_le_univ
  have pm : ∀ i ∈ F, PM (A i) := fun i hi => pm_of_full _ (hA i) (hfull i hi)
  let Light : Finset (Fin 13) → Prop := fun L =>
    ∀ c ∈ L, ∀ p ∈ L, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136
  have hne : (F.powerset.filter Light).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset F, fun c hc => absurd hc (notMem_empty c)⟩⟩
  obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hLF', hLight⟩ := mem_filter.1 hLmem
  have hLF : L ⊆ F := mem_powerset.1 hLF'
  have hheavy : ∀ x ∈ F \ L, ∃ j ∈ L, 136 ≤ (badSet (A x) ∩ badSet (A j)).card := by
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
  have append (S : Finset (Fin 13)) (hSF : S ⊆ F) (m : ℕ)
      (hm : ∀ x ∈ F \ S, m ≤ (B x ∩ S.biUnion B).card) :
      (F.biUnion B).card + m * (F.card-S.card) ≤ (S.biUnion B).card + 756 * (F.card-S.card) := by
    have h := grow_against_union B S (F \ S) m hm
    rw [Finset.union_sdiff_of_subset hSF] at h
    have hs : ∑ x ∈ F \ S, (B x).card ≤ (F \ S).card • 756 :=
      Finset.sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le (A i) (hA i))
    rw [smul_eq_mul, Nat.mul_comm, Finset.card_sdiff_of_subset hSF] at hs
    rw [Finset.card_sdiff_of_subset hSF] at h
    omega
  have mono (S : Finset (Fin 13)) (y z : Fin 13) (hy : y ∈ S) (hz : z ∈ S) (x : Fin 13) :
      (B x ∩ (B y ∪ B z)).card ≤ (B x ∩ S.biUnion B).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨hx, ha⟩ := mem_inter.1 ha
    refine mem_inter.2 ⟨hx, mem_biUnion.2 ?_⟩
    rcases mem_union.1 ha with h | h
    · exact ⟨y, hy, h⟩
    · exact ⟨z, hz, h⟩
  by_cases hk : 2 ≤ L.card
  · have hg := append L hLF 168 (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hheavy x hx
      have hpos : 0 < (L.erase y).card := by rw [card_erase_of_mem hy]; omega
      obtain ⟨z, hz⟩ := card_pos.1 hpos
      obtain ⟨hzy, hzL⟩ := mem_erase.1 hz
      have hyz := hLight z hzL y hy (Ne.symm hzy)
      exact (overlap_pair_ge_168 _ _ _ (pm x (mem_sdiff.1 hx).1) (pm y (hLF hy))
        (pm z (hLF hzL)) hxy hyz).trans (mono L y z hy hzL x))
    have hb := light_budget_any A hA L (fun i hi => hfull i (hLF hi)) hLight
    change (L.biUnion B).card + 40 * Nat.choose L.card 2 ≤ 756 * L.card + 2 * Nat.choose L.card 3 at hb
    have hm := large_core_budget F.card L.card hn hn' hk (card_le_card hLF)
    change (F.biUnion B).card + 536 * (13-F.card) ≤ 8191
    omega
  · have hall : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 136 ≤ (B x ∩ B y).card := by
      intro x hx y hy hxy
      by_contra! h
      have hh : Light {x,y} := by
        intro c hc a ha hac
        simp only [mem_insert, mem_singleton] at hc ha
        rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
        · contradiction
        · simpa [Finset.inter_comm] using h
        · exact h
        · contradiction
      have hmem : {x,y} ∈ F.powerset.filter Light :=
        mem_filter.2 ⟨mem_powerset.2 (insert_subset hx (singleton_subset_iff.2 hy)), hh⟩
      have hh' := hLmax _ hmem
      rw [card_insert_of_notMem (by simpa using hxy), card_singleton] at hh'
      omega
    have close (x y : Fin 13) (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
        (m t : ℕ) (hpair : t ≤ (B x ∩ B y).card)
        (hadd : ∀ z ∈ F \ {x,y}, m ≤ (B z ∩ (B x ∪ B y)).card) :
        (F.biUnion B).card + m * (F.card-2) + t ≤ 1512 + 756 * (F.card-2) := by
      have hs : ({x,y} : Finset (Fin 13)) ⊆ F := insert_subset hx (singleton_subset_iff.2 hy)
      have hg := append {x,y} hs m (by simpa [biUnion_insert, biUnion_singleton] using hadd)
      rw [card_insert_of_notMem (by simpa using hxy), card_singleton, biUnion_insert] at hg
      have es : ({y} : Finset (Fin 13)).biUnion B = B y := by ext a; simp
      rw [es] at hg
      change (F.biUnion B).card + m * (F.card-2) ≤ (B x ∪ B y).card + 756 * (F.card-2) at hg
      have hu := Finset.card_union_add_card_inter (B x) (B y)
      have hx' := card_badSet_full_le (A x) (hA x)
      have hy' := card_badSet_full_le (A y) (hA y)
      change (B x).card ≤ 756 at hx'
      change (B y).card ≤ 756 at hy'
      omega
    by_cases he : ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ 316 ≤ (B x ∩ B y).card
    · obtain ⟨x,hx,y,hy,hxy,ht⟩ := he
      have hh := close x y hx hy hxy 136 316 ht (by
        intro z hz
        obtain ⟨hzF,hzS⟩ := mem_sdiff.1 hz
        have hzx : z ≠ x := fun h => hzS (by simp [h])
        exact (hall z hzF x hx hzx).trans (card_le_card (inter_subset_inter (Subset.refl _) (subset_union_left))))
      change (F.biUnion B).card + 536 * (13-F.card) ≤ 8191
      omega
    · push Not at he
      have eq (x y : Fin 13) (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) : (B x ∩ B y).card = 136 := by
        have h1 := hall x hx y hy hxy
        have h2 := he x hx y hy hxy
        have e := card_inter_pm _ _ (pm x hx) (pm y hy)
        change (B x ∩ B y).card = _ at e
        rw [e] at h1 h2 ⊢
        exact (V_mid _ (dd_le _ _) h1 h2).2
      obtain ⟨S,hSF,hS⟩ := Finset.exists_subset_card_eq (show 2 ≤ F.card by omega)
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.1 hS
      have hx : x ∈ F := hSF (by simp)
      have hy : y ∈ F := hSF (by simp)
      have hh := close x y hx hy hxy 228 136 (hall x hx y hy hxy) (by
        intro z hz
        obtain ⟨hzF,hzS⟩ := mem_sdiff.1 hz
        have hxz : x ≠ z := fun h => hzS (by simp [← h])
        have hyz : y ≠ z := fun h => hzS (by simp [← h])
        exact overlap_pair_ge_228 _ _ _ (pm x hx) (pm y hy) (pm z hzF)
          (eq x y hx hy hxy) (eq x z hx hzF hxz) (eq y z hy hzF hyz))
      change (F.biUnion B).card + 536 * (13-F.card) ≤ 8191
      omega

theorem main_proved : MainStatement := by
  classical
  intro A hA
  by_cases hfew : (univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 5
  · exact at_most_five_full A hA hfew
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
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, hf⟩, hbi⟩)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le
    ((univ.filter fun i => ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i))
    ((univ.filter fun i => ¬ ∀ j, A i j ≠ 0).biUnion fun i => badSet (A i))
  have h3 := large_full_budget A hA (univ.filter fun i => ∀ j, A i j ≠ 0)
    (fun i hi => (mem_filter.1 hi).2) (by omega)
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

#print axioms Spencer13.main_proved
