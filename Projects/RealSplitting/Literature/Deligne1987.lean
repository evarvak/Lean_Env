import Projects.RealSplitting.Defs

/-!
# Deligne, "Un théorème de finitude pour la monodromie" (1987)

P. Deligne, in *Discrete Groups in Geometry and Analysis* (Papers in honor of G. D. Mostow),
Progr. Math. 67, Birkhäuser, 1987, pp. 1–19. Prop 1.13 (as cited in arXiv:2504.21740, Prop 2.1):
`V_ℂ = ⊕ Bᵢ ⊗ Uᵢ` with the `Uᵢ` irreducible and pairwise non-isomorphic, each carrying a polarized
ℂ-VHS (unique up to shift).

We only state the consequences we might use.
-/

open scoped TensorProduct ComplexConjugate

namespace RealSplitting

variable {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- [Deligne 1987, Prop 1.13]. Weakened to: `V_ℂ` is semisimple. -/
axiom deligne_semisimple {ρ : Representation ℝ Γ V} (h : UnderliesPolVHS ρ) :
    (complexify ρ).IsSemisimpleRepresentation

/-- [Deligne 1987, Prop 1.13]. Weakened to: every irreducible subrepresentation `U ⊆ V_ℂ` carries a
`Γ`-invariant nondegenerate Hermitian form (the flat Hermitian form of its polarized ℂ-VHS).
It is indefinite in general: definite of sign `(-1)^p` on the Hodge piece `U^p` at each point. -/
axiom deligne_hermitian {ρ : Representation ℝ Γ V} (h : UnderliesPolVHS ρ)
    (U : Subrepresentation (complexify ρ)) (hU : U.toRepresentation.IsIrreducible) :
    ∃ H : U.toSubmodule →ₗ⋆[ℂ] U.toSubmodule →ₗ[ℂ] ℂ,
      (∀ x, (∀ y, H x y = 0) → x = 0) ∧
      (∀ x y, conj (H x y) = H y x) ∧
      (∀ g x y, H (U.toRepresentation g x) (U.toRepresentation g y) = H x y)

end RealSplitting
