import Projects.RealSplitting.Defs

/-!
General facts about endomorphism algebras End_Γ(-) = `IntertwiningMap ρ ρ`.
Nothing here is specific to the VHS setting.
-/

namespace RealSplitting
open Representation

variable {Γ : Type} [Group Γ]

/-- dim_ℂ End_Γ(V_ℂ) = dim_ℝ End_Γ(V), i.e. End_Γ(V_ℂ) = End_Γ(V) ⊗ ℂ
(taking Γ-invariants commutes with the flat base change ℝ → ℂ). -/
lemma complexification_preserves_endomorphism_dimension
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ Γ V) :
    Module.finrank ℂ (IntertwiningMap (complexify ρ) (complexify ρ)) =
      Module.finrank ℝ (IntertwiningMap ρ ρ) := by
  sorry

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A semisimple complex rep whose only endomorphisms are scalars is irreducible
(two summands would give two independent projections; dim End = 1 also rules out U = 0). -/
lemma semisimple_with_scalar_endomorphisms_is_irreducible (σ : Representation ℂ Γ U)
    (hss : σ.IsSemisimpleRepresentation)
    (hend : Module.finrank ℂ (IntertwiningMap σ σ) = 1) : σ.IsIrreducible := by
  sorry

/-- End_Γ(U ⊕ U) = M₂(End_Γ(U)), so it has four times the dimension. -/
lemma endomorphisms_of_double_have_four_times_dimension (σ : Representation ℂ Γ U) :
    Module.finrank ℂ (IntertwiningMap (σ.prod σ) (σ.prod σ)) =
      4 * Module.finrank ℂ (IntertwiningMap σ σ) := by
  sorry

/-- Isomorphic reps have isomorphic endomorphism algebras (conjugate by the isomorphism). -/
lemma isomorphic_reps_have_equal_endomorphism_dimension {σ : Representation ℂ Γ U}
    {τ : Representation ℂ Γ W} (e : Representation.Equiv σ τ) :
    Module.finrank ℂ (IntertwiningMap σ σ) = Module.finrank ℂ (IntertwiningMap τ τ) := by
  sorry

/-- If W ≅ W' then U ⊕ W ≅ U ⊕ W'. -/
lemma sum_with_isomorphic_reps_is_isomorphic {W' : Type} [AddCommGroup W'] [Module ℂ W']
    (σ : Representation ℂ Γ U) {τ : Representation ℂ Γ W} {τ' : Representation ℂ Γ W'}
    (e : Representation.Equiv τ τ') :
    Nonempty (Representation.Equiv (σ.prod τ) (σ.prod τ')) := by
  sorry

end RealSplitting
