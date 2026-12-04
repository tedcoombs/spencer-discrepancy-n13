import Mathlib
import Challenge
import Solution
import Counting
import SixFull

/-!
# Order 13, ternary Spencer discrepancy: at most seven full rows

`at_most_seven_full`: a ternary 13 × 13 matrix with at most seven rows free of zeros has a
signing with all absolute row sums at most 6.

Seven full rows. Either two of them share at least 136 bad words (`card_biUnion_caseA`, a
star bound around one of the two), or every two share exactly 40, their words are at
distance 5..8, every three share at most two bad words (`card_inter3_le_two`) and the
third Bonferroni inequality bounds the union (`card_biUnion_caseB`).
-/

namespace Spencer13

open Finset

/-! ### Rows with entries `±1` and the columns where a word disagrees with them -/

/-- All entries of the row are `1` or `-1`. -/
def PM (s : Fin 13 → ℤ) : Prop := ∀ j, s j = 1 ∨ s j = -1

lemma PM.neg {s : Fin 13 → ℤ} (h : PM s) : PM (-s) := by
  intro j
  rcases h j with h | h <;> simp [h]

lemma PM.ne_zero {s : Fin 13 → ℤ} (h : PM s) : ∀ j, s j ≠ 0 := by
  intro j
  rcases h j with h | h <;> simp [h]

lemma PM.tern {s : Fin 13 → ℤ} (h : PM s) : Tern s := by
  intro j
  rcases h j with h | h <;> simp [h]

/-- Columns where the signed entry of `s` under the word `b` is not `+1`. -/
def far (s : Fin 13 → ℤ) (b : Fin 13 → Bool) : Finset (Fin 13) :=
  univ.filter fun j => ¬ (s j * signOf b j = 1)

lemma plus_add_far (s : Fin 13 → ℤ) (b : Fin 13 → Bool) :
    plus s b + (far s b).card = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => s j * signOf b j = 1)
  simp only [card_univ, Fintype.card_fin] at h
  exact h

lemma far_neg_card (s : Fin 13 → ℤ) (hs : PM s) (b : Fin 13 → Bool) :
    (far (-s) b).card = plus s b := by
  unfold far plus
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
  rcases hs j with h | h <;> cases hb : b j <;> simp [signOf, h, hb]

/-- For a `±1` row, a word is bad exactly when it is within 3 of the row or of its negative. -/
lemma mem_badSet_iff (r : Fin 13 → ℤ) (hr : PM r) (b : Fin 13 → Bool) :
    b ∈ badSet r ↔ (far r b).card ≤ 3 ∨ (far (-r) b).card ≤ 3 := by
  have h1 := plus_add_far r b
  rw [far_neg_card r hr b]
  simp only [badSet, mem_filter, mem_univ, true_and, supp_of_full r hr.ne_zero]
  omega

lemma dd_neg_right (s t : Fin 13 → ℤ) (hs : PM s) (ht : PM t) :
    dd s (-t) + dd s t = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => s j ≠ t j)
  simp only [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun j => s j ≠ (-t) j) = univ.filter fun j => ¬ (s j ≠ t j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
    rcases hs j with h | h <;> rcases ht j with h' | h' <;> simp [h, h']
  unfold dd
  rw [e]
  omega

lemma dd_neg_left (s t : Fin 13 → ℤ) (hs : PM s) (ht : PM t) :
    dd (-s) t + dd s t = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => s j ≠ t j)
  simp only [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun j => (-s) j ≠ t j) = univ.filter fun j => ¬ (s j ≠ t j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
    rcases hs j with h | h <;> rcases ht j with h' | h' <;> simp [h, h']
  unfold dd
  rw [e]
  omega

/-- Negating either row keeps a distance in `5..8` in `5..8`. -/
lemma mid_of (r t s u : Fin 13 → ℤ) (hr : PM r) (ht : PM t)
    (h : 5 ≤ dd r t ∧ dd r t ≤ 8) (hs : s = r ∨ s = -r) (hu : u = t ∨ u = -t) :
    5 ≤ dd s u ∧ dd s u ≤ 8 := by
  have a1 := dd_neg_right r t hr ht
  have a2 := dd_neg_left r t hr ht
  have a3 := dd_neg_right (-r) t hr.neg ht
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;> omega

/-- Where two `±1` rows differ, exactly one of them disagrees with the word. -/
lemma dd_add_inter (s t : Fin 13 → ℤ) (hs : PM s) (ht : PM t) (b : Fin 13 → Bool) :
    dd s t + 2 * (far s b ∩ far t b).card ≤ (far s b).card + (far t b).card := by
  have hsub : (univ.filter fun j => s j ≠ t j) ⊆
      (far s b ∪ far t b) \ (far s b ∩ far t b) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, far, mem_sdiff, mem_union, mem_inter] at hj ⊢
    rcases hs j with h | h <;> rcases ht j with h' | h' <;> cases hb : b j <;>
      simp [signOf, h, h', hb] at hj ⊢
  have h1 := Finset.card_le_card hsub
  have hi : far s b ∩ far t b ⊆ far s b ∪ far t b :=
    fun j hj => mem_union_left _ (mem_of_mem_inter_left hj)
  rw [Finset.card_sdiff_of_subset hi] at h1
  have h2 := Finset.card_le_card hi
  have h3 := Finset.card_union_add_card_inter (far s b) (far t b)
  unfold dd
  omega

/-- Three `±1` rows pairwise at distance at least 5 have at most one word within 3 of all. -/
lemma unique_near (s1 s2 s3 : Fin 13 → ℤ) (p1 : PM s1) (p2 : PM s2) (p3 : PM s3)
    (m12 : 5 ≤ dd s1 s2) (m13 : 5 ≤ dd s1 s3) (m23 : 5 ≤ dd s2 s3)
    (b b' : Fin 13 → Bool)
    (n1 : (far s1 b).card ≤ 3) (n2 : (far s2 b).card ≤ 3) (n3 : (far s3 b).card ≤ 3)
    (n1' : (far s1 b').card ≤ 3) (n2' : (far s2 b').card ≤ 3) (n3' : (far s3 b').card ≤ 3) :
    b = b' := by
  have dis : ∀ (s t : Fin 13 → ℤ) (c : Fin 13 → Bool), PM s → PM t → 5 ≤ dd s t →
      (far s c).card ≤ 3 → (far t c).card ≤ 3 → ∀ j, j ∈ far s c → j ∈ far t c → False := by
    intro s t c hs ht hd h1 h2 j hj1 hj2
    have h := dd_add_inter s t hs ht c
    have : 0 < (far s c ∩ far t c).card := card_pos.2 ⟨j, mem_inter.2 ⟨hj1, hj2⟩⟩
    omega
  funext j
  by_contra hne
  have key : ∀ s : Fin 13 → ℤ, PM s → j ∈ far s b ∨ j ∈ far s b' := by
    intro s hs
    simp only [far, mem_filter, mem_univ, true_and]
    rcases hs j with h | h <;> cases hb : b j <;> cases hb' : b' j <;>
      simp_all [signOf]
  rcases key s1 p1 with a1 | a1 <;> rcases key s2 p2 with a2 | a2 <;>
    rcases key s3 p3 with a3 | a3 <;>
    first
    | exact dis s1 s2 b p1 p2 m12 n1 n2 j a1 a2
    | exact dis s1 s3 b p1 p3 m13 n1 n3 j a1 a3
    | exact dis s2 s3 b p2 p3 m23 n2 n3 j a2 a3
    | exact dis s1 s2 b' p1 p2 m12 n1' n2' j a1 a2
    | exact dis s1 s3 b' p1 p3 m13 n1' n3' j a1 a3
    | exact dis s2 s3 b' p2 p3 m23 n2' n3' j a2 a3

/-- The orientation of a second row is forced by the orientation of the first. -/
lemma near_of_bad (s1 s2 : Fin 13 → ℤ) (p1 : PM s1) (p2 : PM s2) (b b' : Fin 13 → Bool)
    (n1 : (far s1 b).card ≤ 3) (n1' : (far s1 b').card ≤ 3) (n2 : (far s2 b).card ≤ 3)
    (h : (far s2 b').card ≤ 3 ∨ (far (-s2) b').card ≤ 3) : (far s2 b').card ≤ 3 := by
  rcases h with h | h
  · exact h
  · have a1 := dd_add_inter s1 s2 p1 p2 b
    have a2 := dd_add_inter s1 (-s2) p1 p2.neg b'
    have a3 := dd_neg_right s1 s2 p1 p2
    omega

lemma bad_of (r s : Fin 13 → ℤ) (hr : PM r) (hs : s = r ∨ s = -r) (b : Fin 13 → Bool)
    (hb : b ∈ badSet r) : (far s b).card ≤ 3 ∨ (far (-s) b).card ≤ 3 := by
  have h := (mem_badSet_iff r hr b).1 hb
  rcases hs with rfl | rfl
  · exact h
  · rw [neg_neg]
    exact h.symm

/-- **Triple overlap.** Three `±1` rows pairwise at distance `5..8` share at most two bad
words. -/
theorem card_inter3_le_two (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3)
    (m12 : 5 ≤ dd r1 r2 ∧ dd r1 r2 ≤ 8) (m13 : 5 ≤ dd r1 r3 ∧ dd r1 r3 ≤ 8)
    (m23 : 5 ≤ dd r2 r3 ∧ dd r2 r3 ≤ 8) :
    (badSet r1 ∩ badSet r2 ∩ badSet r3).card ≤ 2 := by
  have hinj : Set.InjOn (fun b : Fin 13 → Bool => decide ((far r1 b).card ≤ 3))
      (↑(badSet r1 ∩ badSet r2 ∩ badSet r3) : Set (Fin 13 → Bool)) := by
    intro b hb b' hb' heq
    simp only [coe_inter, Set.mem_inter_iff, mem_coe] at hb hb'
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    obtain ⟨⟨hb1', hb2'⟩, hb3'⟩ := hb'
    have heq' : (far r1 b).card ≤ 3 ↔ (far r1 b').card ≤ 3 := by simpa using heq
    obtain ⟨s1, o1, n1, n1'⟩ : ∃ s1, (s1 = r1 ∨ s1 = -r1) ∧
        (far s1 b).card ≤ 3 ∧ (far s1 b').card ≤ 3 := by
      by_cases hc : (far r1 b).card ≤ 3
      · exact ⟨r1, Or.inl rfl, hc, heq'.1 hc⟩
      · have hc' : ¬ (far r1 b').card ≤ 3 := fun h => hc (heq'.2 h)
        refine ⟨-r1, Or.inr rfl, ?_, ?_⟩
        · exact ((mem_badSet_iff r1 p1 b).1 hb1).resolve_left hc
        · exact ((mem_badSet_iff r1 p1 b').1 hb1').resolve_left hc'
    obtain ⟨s2, o2, n2⟩ : ∃ s2, (s2 = r2 ∨ s2 = -r2) ∧ (far s2 b).card ≤ 3 := by
      rcases (mem_badSet_iff r2 p2 b).1 hb2 with h | h
      · exact ⟨r2, Or.inl rfl, h⟩
      · exact ⟨-r2, Or.inr rfl, h⟩
    obtain ⟨s3, o3, n3⟩ : ∃ s3, (s3 = r3 ∨ s3 = -r3) ∧ (far s3 b).card ≤ 3 := by
      rcases (mem_badSet_iff r3 p3 b).1 hb3 with h | h
      · exact ⟨r3, Or.inl rfl, h⟩
      · exact ⟨-r3, Or.inr rfl, h⟩
    have q1 : PM s1 := by rcases o1 with rfl | rfl; exacts [p1, p1.neg]
    have q2 : PM s2 := by rcases o2 with rfl | rfl; exacts [p2, p2.neg]
    have q3 : PM s3 := by rcases o3 with rfl | rfl; exacts [p3, p3.neg]
    have n2' := near_of_bad s1 s2 q1 q2 b b' n1 n1' n2 (bad_of r2 s2 p2 o2 b' hb2')
    have n3' := near_of_bad s1 s3 q1 q3 b b' n1 n1' n3 (bad_of r3 s3 p3 o3 b' hb3')
    exact unique_near s1 s2 s3 q1 q2 q3 (mid_of r1 r2 s1 s2 p1 p2 m12 o1 o2).1
      (mid_of r1 r3 s1 s3 p1 p3 m13 o1 o3).1 (mid_of r2 r3 s2 s3 p2 p3 m23 o2 o3).1
      b b' n1 n2 n3 n1' n2' n3'
  have h := Finset.card_le_card_of_injOn (t := (univ : Finset Bool)) _
    (fun _ _ => mem_univ _) hinj
  simpa using h

/-! ### Union bounds for families of sets of words -/

/-- Words lying in every `B i`, `i ∈ T`. -/
def cap (B : Fin 13 → Finset (Fin 13 → Bool)) (T : Finset (Fin 13)) :
    Finset (Fin 13 → Bool) :=
  univ.filter fun b => ∀ i ∈ T, b ∈ B i

/-- Double counting: sets of `k` members of `F` all containing `b`, summed over `b`. -/
lemma sum_choose (B : Fin 13 → Finset (Fin 13 → Bool)) (F : Finset (Fin 13)) (k : ℕ) :
    ∑ b : Fin 13 → Bool, ((F.filter fun i => b ∈ B i).card).choose k
      = ∑ T ∈ F.powersetCard k, (cap B T).card := by
  have h : ∀ b : Fin 13 → Bool, ((F.filter fun i => b ∈ B i).card).choose k
      = ∑ T ∈ F.powersetCard k, if (∀ i ∈ T, b ∈ B i) then 1 else 0 := by
    intro b
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, Finset.subset_iff]
    constructor
    · exact fun h => ⟨⟨fun i hi => (h.1 hi).1, h.2⟩, fun i hi => (h.1 hi).2⟩
    · exact fun h => ⟨fun i hi => ⟨h.1.1 hi, h.2 i hi⟩, h.1.2⟩
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [cap, Finset.card_filter]

/-- Third Bonferroni inequality for at most seven sets. -/
lemma bonferroni (B : Fin 13 → Finset (Fin 13 → Bool)) (F : Finset (Fin 13))
    (hF : F.card ≤ 7) :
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
  have hm : (F.filter fun i => b ∈ B i).card ≤ 7 := (card_filter_le _ _).trans hF
  have hpos : b ∈ F.biUnion B → 0 < (F.filter fun i => b ∈ B i).card := by
    intro hb
    obtain ⟨i, hi, hbi⟩ := mem_biUnion.1 hb
    exact card_pos.2 ⟨i, mem_filter.2 ⟨hi, hbi⟩⟩
  generalize (F.filter fun i => b ∈ B i).card = m at hm hpos
  split_ifs with hb
  · have := hpos hb
    interval_cases m <;> decide
  · interval_cases m <;> decide

/-- Star bound around the centre `c`. -/
lemma star (B : Fin 13 → Finset (Fin 13 → Bool)) (F : Finset (Fin 13)) (c : Fin 13)
    (hc : c ∈ F) :
    (F.biUnion B).card + ∑ i ∈ F.erase c, (B i ∩ B c).card ≤ ∑ i ∈ F, (B i).card := by
  have hsub : F.biUnion B ⊆ B c ∪ (F.erase c).biUnion (fun i => B i \ B c) := by
    intro b hb
    obtain ⟨i, hi, hbi⟩ := mem_biUnion.1 hb
    by_cases hbc : b ∈ B c
    · exact mem_union_left _ hbc
    · refine mem_union_right _ (mem_biUnion.2
        ⟨i, mem_erase.2 ⟨?_, hi⟩, mem_sdiff.2 ⟨hbi, hbc⟩⟩)
      rintro rfl
      exact hbc hbi
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (B c) ((F.erase c).biUnion fun i => B i \ B c)
  have h3 : ((F.erase c).biUnion fun i => B i \ B c).card
      ≤ ∑ i ∈ F.erase c, (B i \ B c).card := Finset.card_biUnion_le
  have h4 : ∑ i ∈ F.erase c, (B i \ B c).card + ∑ i ∈ F.erase c, (B i ∩ B c).card
      = ∑ i ∈ F.erase c, (B i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.card_sdiff_add_card_inter _ _)
  have h5 : (B c).card + ∑ i ∈ F.erase c, (B i).card = ∑ i ∈ F, (B i).card :=
    Finset.add_sum_erase F (fun i => (B i).card) hc
  omega

/-! ### Seven full rows -/

lemma V_small (d : ℕ) (hd : d ≤ 13) (h : V d < 136) : 5 ≤ d ∧ d ≤ 8 ∧ V d = 40 := by
  interval_cases d <;>
    first
    | exact ⟨by norm_num, by norm_num, by decide +kernel⟩
    | exact absurd h (by decide +kernel)

lemma card_badSet_full_le (r : Fin 13 → ℤ) (hr : Tern r) : (badSet r).card ≤ 756 := by
  rw [card_badSet r hr]
  exact W_le_756 _ (supp_le _)

/-- **Case A.** Seven full rows, two of which share at least 136 bad words, are together
bad on at most 4956 words. -/
theorem card_biUnion_caseA (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 7)
    (c p : Fin 13) (hc : c ∈ F) (hp : p ∈ F) (hpc : p ≠ c)
    (hbig : 136 ≤ (badSet (A p) ∩ badSet (A c)).card) :
    (F.biUnion fun i => badSet (A i)).card ≤ 4956 := by
  have h1 := star (fun i => badSet (A i)) F c hc
  beta_reduce at h1
  have h2 : ∑ i ∈ F, (badSet (A i)).card ≤ F.card • 756 :=
    Finset.sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le (A i) (hA i))
  have hp' : p ∈ F.erase c := mem_erase.2 ⟨hpc, hp⟩
  have h3 : (badSet (A p) ∩ badSet (A c)).card
      + ∑ i ∈ (F.erase c).erase p, (badSet (A i) ∩ badSet (A c)).card
      = ∑ i ∈ F.erase c, (badSet (A i) ∩ badSet (A c)).card :=
    Finset.add_sum_erase (F.erase c) (fun i => (badSet (A i) ∩ badSet (A c)).card) hp'
  have h4 : ((F.erase c).erase p).card • 40
      ≤ ∑ i ∈ (F.erase c).erase p, (badSet (A i) ∩ badSet (A c)).card := by
    refine Finset.card_nsmul_le_sum _ _ _ (fun i hi => ?_)
    have hi' : i ∈ F := mem_of_mem_erase (mem_of_mem_erase hi)
    exact forty_le_card_inter (A i) (A c) (hA i) (hA c) (hfull i hi') (hfull c hc)
  have h5 : ((F.erase c).erase p).card = 5 := by
    rw [Finset.card_erase_of_mem hp', Finset.card_erase_of_mem hc, hcard]
  rw [h5] at h4
  rw [hcard] at h2
  simp only [smul_eq_mul] at h2 h4
  omega

/-- **Case B.** Seven full rows, every two of which share fewer than 136 bad words, are
together bad on at most 4522 words. -/
theorem card_biUnion_caseB (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 7)
    (hsmall : ∀ c ∈ F, ∀ p ∈ F, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136) :
    (F.biUnion fun i => badSet (A i)).card ≤ 4522 := by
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
  have c1 : Nat.choose 7 1 = 7 := by decide
  have c2 : Nat.choose 7 2 = 21 := by decide
  have c3 : Nat.choose 7 3 = 35 := by decide
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  simp only [smul_eq_mul] at h1 h2 h3
  omega

/-- Seven full rows are together bad on at most 4956 words. -/
theorem card_biUnion_seven_le (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0) (hcard : F.card = 7) :
    (F.biUnion fun i => badSet (A i)).card ≤ 4956 := by
  by_cases h : ∃ c ∈ F, ∃ p ∈ F, p ≠ c ∧ 136 ≤ (badSet (A p) ∩ badSet (A c)).card
  · obtain ⟨c, hc, p, hp, hpc, hbig⟩ := h
    exact card_biUnion_caseA A hA F hfull hcard c p hc hp hpc hbig
  · have hsmall : ∀ c ∈ F, ∀ p ∈ F, p ≠ c →
        (badSet (A p) ∩ badSet (A c)).card < 136 := by
      intro c hc p hp hpc
      by_contra hn
      exact h ⟨c, hc, p, hp, hpc, by omega⟩
    have := card_biUnion_caseB A hA F hfull hcard hsmall
    omega

theorem at_most_seven_full (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    [DecidablePred fun i => ∀ j, A i j ≠ 0]
    (hfew : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 7) :
    ∃ x : Fin 13 → ℤ, IsSigning x ∧ RowSumsWithin A x 6 := by
  by_cases h6 : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card ≤ 6
  · exact at_most_six_full A hA h6
  have h7 : (Finset.univ.filter fun i => ∀ j, A i j ≠ 0).card = 7 := by omega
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
  have h3 := card_biUnion_seven_le A hA _ (fun i hi => (Finset.mem_filter.1 hi).2) h7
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
