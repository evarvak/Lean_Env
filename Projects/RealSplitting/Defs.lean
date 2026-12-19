import Mathlib

/-!
# Definitions for the real-splitting project

Local systems on a connected space `S` are the same thing as finite-dimensional representations
of `Γ = π₁(S)`. We work with representations of an arbitrary group `Γ` throughout (Mathlib's
`Representation k Γ V`, i.e. a monoid hom `Γ →* (V →ₗ[k] V)`).

* `complexify ρ`  : `V_ℂ = ℂ ⊗_ℝ V` with the induced action.
* `Conj U`, `conjRep σ` : the complex-conjugate representation `Ū` (same group, same action,
  scalars acting through complex conjugation).
* `UnderliesPolVHS ρ` : BLACK BOX. "ρ is the monodromy of a polarizable ℝ-VHS".
  Only the properties axiomatized below and in `Literature/` are known about it.

Mathlib provides: `Representation.IsIrreducible`, `Representation.IsSemisimpleRepresentation`,
`Representation.Equiv ρ σ` (isomorphism of representations), `Representation.prod` (direct sum),
`Representation.IntertwiningMap`.
-/

open scoped TensorProduct ComplexConjugate

namespace RealSplitting

variable {Γ : Type} [Group Γ]

/-! ## Complexification -/

section Complexify

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The complexification `V_ℂ = ℂ ⊗_ℝ V` of a real representation. -/
noncomputable def complexify (ρ : Representation ℝ Γ V) : Representation ℂ Γ (ℂ ⊗[ℝ] V) where
  toFun g := (ρ g).baseChange ℂ
  map_one' := by simp
  map_mul' g h := by simp [Module.End.mul_eq_comp, LinearMap.baseChange_comp]

@[simp] lemma complexify_apply_tmul (ρ : Representation ℝ Γ V) (g : Γ) (z : ℂ) (v : V) :
    complexify ρ g (z ⊗ₜ v) = z ⊗ₜ ρ g v := rfl

end Complexify

/-! ## Complex conjugate representation -/

section Conj

/-- Type synonym for `U` with the conjugate complex structure: `c • x := conj c • x`. -/
def Conj (U : Type) : Type := U

variable {U : Type} [AddCommGroup U] [Module ℂ U]

instance : AddCommGroup (Conj U) := inferInstanceAs (AddCommGroup U)

noncomputable instance : Module ℂ (Conj U) :=
  Module.compHom U (starRingEnd ℂ)

/-- The identity map `U → Ū` (it is conjugate-linear). -/
def toConj : U ≃+ Conj U := AddEquiv.refl U

lemma toConj_smul (c : ℂ) (x : U) : toConj (c • x) = conj c • toConj x := by
  change c • x = conj (conj c) • x
  simp

/-- The complex-conjugate representation `Ū` of a complex representation `U`. -/
noncomputable def conjRep (σ : Representation ℂ Γ U) : Representation ℂ Γ (Conj U) where
  toFun g :=
    { toFun := fun x => toConj (σ g (toConj.symm x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => (σ g).map_smul (conj c) (toConj.symm x) }
  map_one' := by ext x; change σ 1 x = x; simp; rfl
  map_mul' g h := by ext x; change σ (g * h) x = σ g (σ h x); simp; rfl

instance [FiniteDimensional ℂ U] : FiniteDimensional ℂ (Conj U) := by
  sorry -- routine: same underlying real space

end Conj

/-! ## The three splitting types (arXiv:2504.21740, Prop 2.2)

The paper writes the isotypic factors of `V_ℂ` as `B ⊗ W_ℂ`, `(B ⊗ U) ⊕ (B̄ ⊗ Ū)`, `B ⊗ U`.
Because we assume `V_ℝ` is irreducible, the multiplicity spaces `B` are forced, so we state the
cases directly as isomorphism types of `V_ℂ`. In the quaternionic case, the paper's extra condition
"`U^{⊕2} ≅ W_ℂ` for an irreducible real `W`" holds automatically with `W = V_ℝ`. -/

section Types

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- (R) Real type: `V_ℂ` stays irreducible. -/
def IsRealType (ρ : Representation ℝ Γ V) : Prop :=
  (complexify ρ).IsIrreducible

/-- (C) Complex type: `V_ℂ ≅ U ⊕ Ū` for an irreducible `U` with `U ≇ Ū`. -/
def IsComplexType (ρ : Representation ℝ Γ V) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
    (σ : Representation ℂ Γ U),
    σ.IsIrreducible ∧ IsEmpty (Representation.Equiv σ (conjRep σ)) ∧
    Nonempty (Representation.Equiv (complexify ρ) (σ.prod (conjRep σ)))

/-- (Q) Quaternionic type: `V_ℂ ≅ U ⊕ U` for an irreducible `U`. -/
def IsQuaternionicType (ρ : Representation ℝ Γ V) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
    (σ : Representation ℂ Γ U),
    σ.IsIrreducible ∧ Nonempty (Representation.Equiv (complexify ρ) (σ.prod σ))

end Types

/-! ## Black box: polarizable ℝ-variations of Hodge structure -/

section VHS

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- BLACK BOX. `UnderliesPolVHS ρ` means: `Γ = π₁(S)` for a connected complex manifold `S`, and the
real local system on `S` with monodromy `ρ` underlies a polarizable ℝ-VHS. Nothing about it
is known except the axioms stated in this file and in `Literature/`. -/
opaque UnderliesPolVHS (ρ : Representation ℝ Γ V) : Prop

/-- (Definition of a polarization.) A polarizable ℝ-VHS of weight `w` carries a flat (= `Γ`-invariant)
nondegenerate bilinear form `q`, symmetric if `w` is even and alternating if `w` is odd.
This is part of the definition, not a citation. -/
axiom UnderliesPolVHS.exists_polarization {ρ : Representation ℝ Γ V} (h : UnderliesPolVHS ρ) :
    ∃ q : LinearMap.BilinForm ℝ V,
      q.Nondegenerate ∧ (∀ g x y, q (ρ g x) (ρ g y) = q x y) ∧
      ((∀ x y, q x y = q y x) ∨ (∀ x y, q x y = - q y x))

end VHS

end RealSplitting
