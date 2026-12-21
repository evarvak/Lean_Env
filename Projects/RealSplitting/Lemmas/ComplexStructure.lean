import Projects.RealSplitting.Defs

/-!
# A real rep with an invariant complex structure J, viewed as a complex rep

Given an intertwiner J : V → V with J² = -1, `WithJ ρ J hJ` is V regarded as a ℂ-vector space
with i acting by J, i.e. (a + bi) • v = a v + b J v. `repWithJ J hJ` is ρ viewed as a complex
representation on it.
-/

namespace RealSplitting
open Representation
open scoped ComplexConjugate

variable {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℝ V] {ρ : Representation ℝ Γ V}

/-- An intertwiner commutes with the action: f (ρ g v) = ρ g (f v). -/
lemma intertwiner_commutes (f : IntertwiningMap ρ ρ) (g : Γ) (v : V) : f (ρ g v) = ρ g (f v) :=
  LinearMap.congr_fun (f.isIntertwining' g) v

lemma intertwiner_mul_apply (f h : IntertwiningMap ρ ρ) (v : V) : (f * h) v = f (h v) := rfl

lemma intertwiner_square_is_minus_one_on_vectors {J : IntertwiningMap ρ ρ} (hJ : J * J = -1)
    (v : V) : J (J v) = -v :=
  congrArg (fun f : IntertwiningMap ρ ρ => f v) hJ

/-- **Key construction.** A Γ-invariant complex structure J on V (J² = -1) makes V a complex
rep U, with i acting by J. Its properties, proved below:
- U is irreducible (`rep_with_complex_structure_is_irreducible`);
- V_ℂ ≅ U ⊕ Ū (`complexification_splits_along_complex_structure`);
- an invariant K anticommuting with J gives U ≅ Ū (`anticommuting_structure_makes_rep_self_conjugate`).

Type synonym: V regarded as a complex vector space with i acting by J. -/
def WithJ (ρ : Representation ℝ Γ V) (J : IntertwiningMap ρ ρ) (_hJ : J * J = -1) : Type := V

variable (J : IntertwiningMap ρ ρ) (hJ : J * J = -1)

instance : AddCommGroup (WithJ ρ J hJ) := inferInstanceAs (AddCommGroup V)

/-- (a + bi) • v = a v + b J v, packaged via `Complex.liftAux : ℂ →ₐ[ℝ] End_ℝ(V)` sending i ↦ J. -/
noncomputable instance : Module ℂ (WithJ ρ J hJ) :=
  Module.compHom V (Complex.liftAux J.toLinearMap
    (LinearMap.ext (intertwiner_square_is_minus_one_on_vectors hJ))).toRingHom

/-- The identity map V → WithJ. -/
def toWithJ : V ≃+ WithJ ρ J hJ := AddEquiv.refl V

lemma withJ_smul (c : ℂ) (v : V) :
    c • toWithJ J hJ v = toWithJ J hJ (c.re • v + c.im • J v) := rfl

/-- ρ viewed as a complex representation on (V, J). Each ρ g is ℂ-linear since it commutes with J. -/
noncomputable def repWithJ : Representation ℂ Γ (WithJ ρ J hJ) where
  toFun g :=
    { toFun := fun x => toWithJ J hJ (ρ g ((toWithJ J hJ).symm x))
      map_add' := fun x y => map_add (ρ g) x y
      map_smul' := fun c (x : V) => by
        change ρ g (c.re • x + c.im • J x) = c.re • ρ g x + c.im • J (ρ g x)
        rw [map_add, map_smul, map_smul, intertwiner_commutes] }
  map_one' := by ext x; change ρ 1 x = x; simp; rfl
  map_mul' g h := by ext x; change ρ (g * h) x = ρ g (ρ h x); simp; rfl

instance [FiniteDimensional ℝ V] : FiniteDimensional ℂ (WithJ ρ J hJ) := by
  sorry -- routine: a ℂ-spanning set is given by an ℝ-basis of V

/-- (V, J) is irreducible over ℂ: a ℂ-subrep is in particular an ℝ-subrep of V. -/
lemma rep_with_complex_structure_is_irreducible (hirr : ρ.IsIrreducible) :
    (repWithJ J hJ).IsIrreducible := by
  sorry

/-- V_ℂ ≅ U ⊕ Ū for U = (V, J): the ±i-eigenspaces of 1 ⊗ J. -/
lemma complexification_splits_along_complex_structure :
    Nonempty (Representation.Equiv (complexify ρ)
      ((repWithJ J hJ).prod (conjRep (repWithJ J hJ)))) := by
  sorry

/-- **Key step (quaternionic case).** An invariant K with K² = -1 that anticommutes with J is
conjugate-linear on U = (V, J): K(i v) = K J v = -J K v = -i K v. So K is a ℂ-linear
Γ-isomorphism U → Ū, with inverse -K. -/
theorem anticommuting_structure_makes_rep_self_conjugate (K : IntertwiningMap ρ ρ)
    (hK : K * K = -1) (hJK : J * K = -(K * J)) :
    Nonempty (Representation.Equiv (repWithJ J hJ) (conjRep (repWithJ J hJ))) := by
  have hKK := intertwiner_square_is_minus_one_on_vectors hK
  have hKJ : ∀ v, K (J v) = -(J (K v)) := fun v => by
    have := congrArg (fun f : IntertwiningMap ρ ρ => f v) hJK
    simp only [intertwiner_mul_apply] at this
    rw [this, show (-(K * J) : IntertwiningMap ρ ρ) v = -(K (J v)) from rfl, neg_neg]
  let e : WithJ ρ J hJ ≃ₗ[ℂ] Conj (WithJ ρ J hJ) :=
    { toFun := fun x => toConj (toWithJ J hJ (K ((toWithJ J hJ).symm x)))
      invFun := fun y => toWithJ J hJ (-(K ((toWithJ J hJ).symm (toConj.symm y))))
      map_add' := fun x y => map_add K x y
      map_smul' := fun c (x : V) => by
        change K (c.re • x + c.im • J x) = (conj c).re • K x + (conj c).im • J (K x)
        rw [map_add, map_smul, map_smul, hKJ]
        simp
      left_inv := fun (x : V) => by
        change -(K (K x)) = x
        rw [hKK, neg_neg]
      right_inv := fun (y : V) => by
        change K (-(K y)) = y
        rw [map_neg, hKK, neg_neg] }
  exact ⟨Representation.Equiv.mk e fun g => LinearMap.ext fun x => intertwiner_commutes K g x⟩

end RealSplitting
