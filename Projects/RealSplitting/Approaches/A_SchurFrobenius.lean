import Projects.RealSplitting.Lemmas.Basic
import Projects.RealSplitting.Lemmas.Endomorphisms
import Projects.RealSplitting.Lemmas.ComplexStructure
import Projects.RealSplitting.Literature.Frobenius1878

/-!
# Approach A: Schur + Frobenius (no Hodge theory)

D = End_Γ(V) is a finite-dimensional real division algebra (Schur), so D ≅ ℝ, ℂ or ℍ (Frobenius).
- D ≅ ℝ: dim_ℂ End_Γ(V_ℂ) = 1 and V_ℂ is semisimple, so V_ℂ is irreducible.
- D ≅ ℂ: J = i ∈ D makes V a complex rep U with V_ℂ ≅ U ⊕ Ū.
  If U ≅ Ū, then dim End_Γ(V_ℂ) = 4, but it is dim_ℝ ℂ = 2.
- D ≅ ℍ: J = i makes V a complex rep U with V_ℂ ≅ U ⊕ Ū; j is an antilinear Γ-automorphism of U,
  so U ≅ Ū and V_ℂ ≅ U ⊕ U.
-/

open scoped Quaternion

namespace RealSplitting
open Representation

variable {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Schur + Frobenius: End_Γ(V) is ℝ, ℂ or ℍ. -/
theorem endomorphisms_of_irreducible_are_real_complex_or_quaternions
    (ρ : Representation ℝ Γ V) (hirr : ρ.IsIrreducible) :
    Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] ℝ) ∨ Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] ℂ) ∨
      Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] ℍ[ℝ]) := by
  -- Mathlib: End of a simple module is a division ring; transport along End_Γ(V) ≃ End_{ℝ[Γ]}(V).
  let E := IntertwiningMap.equivAlgEnd (ρ := ρ)
  have : FiniteDimensional ℝ (Module.End (MonoidAlgebra ℝ Γ) ρ.asModule) :=
    Module.Finite.equiv E.toLinearEquiv
  rcases frobenius (Module.End (MonoidAlgebra ℝ Γ) ρ.asModule) with h | h | h
  · obtain ⟨e⟩ := h; exact Or.inl ⟨E.trans e⟩
  · obtain ⟨e⟩ := h; exact Or.inr (Or.inl ⟨E.trans e⟩)
  · obtain ⟨e⟩ := h; exact Or.inr (Or.inr ⟨E.trans e⟩)

/-- **Key construction.** A Γ-invariant complex structure J on V makes V a complex rep U
(i acts by J). Then
- U is irreducible: its ℂ-subreps are in particular ℝ-subreps of V;
- V_ℂ ≅ U ⊕ Ū: split V_ℂ into the ±i-eigenspaces of J ⊗ 1;
- an invariant K with K² = -1 that anticommutes with J is an antilinear Γ-automorphism of U,
  so U ≅ Ū. -/
lemma complex_structure_splits_complexification (ρ : Representation ℝ Γ V)
    (hirr : ρ.IsIrreducible) (J : IntertwiningMap ρ ρ) (hJ : J * J = -1) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
      (σ : Representation ℂ Γ U), σ.IsIrreducible ∧
      Nonempty (Representation.Equiv (complexify ρ) (σ.prod (conjRep σ))) ∧
      ((∃ K : IntertwiningMap ρ ρ, K * K = -1 ∧ J * K = -(K * J)) →
        Nonempty (Representation.Equiv σ (conjRep σ))) := by
  -- U = (V, J), see `Lemmas/ComplexStructure.lean`.
  refine ⟨WithJ ρ J hJ, inferInstance, inferInstance, inferInstance, repWithJ J hJ,
    rep_with_complex_structure_is_irreducible J hJ hirr,
    complexification_splits_along_complex_structure J hJ, ?_⟩
  rintro ⟨K, hK, hJK⟩
  exact anticommuting_structure_makes_rep_self_conjugate J hJ K hK hJK

/-- If End_Γ(V) = ℝ (only scalars commute with Γ), then V_ℂ is irreducible.
Only uses dim End_Γ(V) = 1. -/
theorem real_type_if_endomorphism_algebra_is_R (ρ : Representation ℝ Γ V)
    (hirr : ρ.IsIrreducible) (h : Module.finrank ℝ (IntertwiningMap ρ ρ) = 1) : IsRealType ρ := by
  unfold IsRealType
  apply semisimple_with_scalar_endomorphisms_is_irreducible
  · exact complexification_of_irreducible_is_semisimple ρ hirr
  · rw [complexification_preserves_endomorphism_dimension, h]

/-- If End_Γ(V) ≅ ℂ, then V_ℂ ≅ U ⊕ Ū with U irreducible and U ≇ Ū. -/
theorem complex_type_if_endomorphism_algebra_is_C (ρ : Representation ℝ Γ V) (hirr : ρ.IsIrreducible)
    (e : IntertwiningMap ρ ρ ≃ₐ[ℝ] ℂ) : IsComplexType ρ := by
  have hJ : e.symm Complex.I * e.symm Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  obtain ⟨U, iU, mU, fU, σ, hσ, ⟨φ⟩, -⟩ := complex_structure_splits_complexification ρ hirr _ hJ
  refine ⟨U, iU, mU, fU, σ, hσ, ⟨fun ψ => ?_⟩, ⟨φ⟩⟩
  -- If U ≅ Ū then V_ℂ ≅ U ⊕ U, so dim End_Γ(V_ℂ) = 4 · 1. But it equals dim_ℝ ℂ = 2.
  obtain ⟨χ⟩ := sum_with_isomorphic_reps_is_isomorphic σ ψ.symm
  have h := isomorphic_reps_have_equal_endomorphism_dimension (φ.trans χ)
  rw [complexification_preserves_endomorphism_dimension, e.toLinearEquiv.finrank_eq,
    Complex.finrank_real_complex, endomorphisms_of_double_have_four_times_dimension,
    IsIrreducible.finrank_intertwiningMap_self] at h
  omega

/-- If End_Γ(V) ≅ ℍ, then V_ℂ ≅ U ⊕ U with U irreducible. -/
theorem quaternionic_type_if_endomorphism_algebra_is_H (ρ : Representation ℝ Γ V)
    (hirr : ρ.IsIrreducible) (e : IntertwiningMap ρ ρ ≃ₐ[ℝ] ℍ[ℝ]) : IsQuaternionicType ρ := by
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hi : i * i = -1 := by ext <;> simp [i]
  have hj : j * j = -1 := by ext <;> simp [j]
  have hij : i * j = -(j * i) := by ext <;> simp [i, j]
  obtain ⟨U, iU, mU, fU, σ, hσ, ⟨φ⟩, hK⟩ := complex_structure_splits_complexification ρ hirr
    (e.symm i) (by rw [← map_mul, hi, map_neg, map_one])
  obtain ⟨ψ⟩ := hK ⟨e.symm j, by rw [← map_mul, hj, map_neg, map_one],
    by rw [← map_mul, ← map_mul, hij, map_neg]⟩
  -- V_ℂ ≅ U ⊕ Ū ≅ U ⊕ U
  obtain ⟨χ⟩ := sum_with_isomorphic_reps_is_isomorphic σ ψ.symm
  exact ⟨U, iU, mU, fU, σ, hσ, ⟨φ.trans χ⟩⟩

/-- Prop 2.2 without the VHS hypothesis. -/
theorem irreducible_real_rep_has_real_complex_or_quaternionic_type
    (ρ : Representation ℝ Γ V) (hirr : ρ.IsIrreducible) :
    IsRealType ρ ∨ IsComplexType ρ ∨ IsQuaternionicType ρ := by
  rcases endomorphisms_of_irreducible_are_real_complex_or_quaternions ρ hirr with h | h | h
  · obtain ⟨e⟩ := h
    exact Or.inl (real_type_if_endomorphism_algebra_is_R ρ hirr
      (by rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]))
  · obtain ⟨e⟩ := h; exact Or.inr (Or.inl (complex_type_if_endomorphism_algebra_is_C ρ hirr e))
  · obtain ⟨e⟩ := h; exact Or.inr (Or.inr (quaternionic_type_if_endomorphism_algebra_is_H ρ hirr e))

end RealSplitting
