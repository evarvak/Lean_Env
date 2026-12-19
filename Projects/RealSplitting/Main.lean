import Projects.RealSplitting.Approaches.A_SchurFrobenius

/-!
# Main target

[arXiv:2504.21740, Prop 2.2] Let `V_ℝ` be an irreducible real local system underlying a polarizable
ℝ-VHS. Then `V_ℂ` is of real, complex, or quaternionic type.
(Definitions of the three types: `Defs.lean`.)
-/

namespace RealSplitting

theorem prop_2_2 {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ Γ V)
    (hirr : ρ.IsIrreducible) (hvhs : UnderliesPolVHS ρ) :
    IsRealType ρ ∨ IsComplexType ρ ∨ IsQuaternionicType ρ :=
  -- Approach A (Schur + Frobenius); does not use `hvhs`.
  irreducible_real_rep_has_real_complex_or_quaternionic_type ρ hirr

end RealSplitting
