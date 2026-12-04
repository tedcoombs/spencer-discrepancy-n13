import TenFull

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

lemma large_core_budget (n k : ℕ) (hn : 11 ≤ n) (hn' : n ≤ 13)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    756*k + 2*(k.choose 3) + 588*(n-k) + 536*(13-n) ≤ 8191 + 40*(k.choose 2) := by
  interval_cases n <;> interval_cases k <;> decide

end Spencer13

#print axioms Spencer13.grow_against_union
#print axioms Spencer13.large_core_budget
