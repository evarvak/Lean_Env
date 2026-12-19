import Projects.RealSplitting.Defs

/-!
# Basic facts about complexification and conjugation (pure algebra, no VHS)
-/

open scoped TensorProduct

namespace RealSplitting

variable {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- `V_ℂ` is isomorphic to its own conjugate (via `z ⊗ v ↦ conj z ⊗ v`). -/
lemma complexification_is_self_conjugate (ρ : Representation ℝ Γ V) :
    Nonempty (Representation.Equiv (conjRep (complexify ρ)) (complexify ρ)) := by
  sorry

/-- The complexification of an irreducible real representation is semisimple
(Galois descent: for `U ⊆ V_ℂ`, both `U + Ū` and `U ∩ Ū` are defined over `ℝ`). -/
lemma complexification_of_irreducible_is_semisimple (ρ : Representation ℝ Γ V) (hirr : ρ.IsIrreducible) :
    (complexify ρ).IsSemisimpleRepresentation := by
  sorry

end RealSplitting
