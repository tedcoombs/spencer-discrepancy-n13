import UniformSolution

#print axioms Spencer13.main_proved
#check (Spencer13.main_proved : Spencer13.MainStatement)

/-- The statement proved is literally the one in `Challenge.lean`. -/
example : Spencer13.MainStatement = (∀ A : Matrix (Fin 13) (Fin 13) ℤ, Spencer13.IsTernary A →
    ∃ x : Fin 13 → ℤ, Spencer13.IsSigning x ∧ Spencer13.RowSumsWithin A x 6) := rfl
