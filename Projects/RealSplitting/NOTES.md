# RealSplitting

## Goal
[arXiv:2504.21740, Prop 2.2] If V_ℝ is an irreducible real local system underlying a polarizable
ℝ-VHS, then V_ℂ is of real type (irreducible), complex type (U ⊕ Ū with U ≇ Ū), or quaternionic
type (U ⊕ U). → `Main.lean` (`prop_2_2`)
Keep the VHS hypothesis in the statement even if the proof doesn't use it: it shows the result applies in our setting.

## Where things are
- Local systems are modeled as representations of an arbitrary group Γ (= π₁): Mathlib `Representation ℝ Γ V`.
- Complexification V_ℂ → `Defs.lean` (`complexify`). Conjugate rep Ū → `Defs.lean` (`Conj`, `conjRep`).
- The three types → `Defs.lean` (`IsRealType`, `IsComplexType`, `IsQuaternionicType`). The paper's
  multiplicity spaces B are dropped, because irreducibility of V_ℝ forces them.
- **Black box** "underlies a polarizable ℝ-VHS" → `Defs.lean` (`UnderliesPolVHS`, an `opaque` predicate).
  Known about it: only an invariant nondegenerate symmetric/alternating form q (`exists_polarization`),
  plus the Deligne axioms below.
- Cited: Deligne 1987 Prop 1.13 → `Literature/Deligne1987.lean`: V_ℂ semisimple (`deligne_semisimple`);
  each irreducible U ⊆ V_ℂ has an invariant nondegenerate Hermitian form (`deligne_hermitian`).
- Cited: Frobenius 1878, real division algebras are ℝ, ℂ, ℍ → `Literature/Frobenius1878.lean`.
- Mathlib: Schur over ℂ (`Representation.IsIrreducible.finrank_intertwiningMap_self`, which says the
  intertwiners of an irreducible rep are just scalars). Also irreducible/semisimple reps,
  `Representation.Equiv` (isomorphism), `Representation.prod` (⊕). The endomorphism ring of a simple
  module is a division ring (`Module.End` instance).
- Sorry'd basics → `Lemmas/Basic.lean`: V_ℂ ≅ conj(V_ℂ); complexification of an irreducible real rep is semisimple.
- Sorry'd facts about End_Γ → `Lemmas/Endomorphisms.lean`: dim End_Γ(V_ℂ) = dim End_Γ(V);
  semisimple + dim End = 1 ⇒ irreducible; dim End(U⊕U) = 4·dim End(U); ≅ preserves dim End; U⊕W ≅ U⊕W'.

## Current approach / status
**Approach A (Schur + Frobenius)** → `Approaches/A_SchurFrobenius.lean`. `prop_2_2` in Main applies it
(does not use the VHS hypothesis). The approach file itself has no `sorry`s. What remains are
routine `sorry`s in `Lemmas/` and `Defs.lean`.
- U = "V with i acting by J" → `Lemmas/ComplexStructure.lean` (`WithJ`, `repWithJ`).
  Anticommuting K ⇒ U ≅ Ū is proved (`anticommuting_structure_makes_rep_self_conjugate`).
  Still `sorry`: U irreducible, V_ℂ ≅ U ⊕ Ū, dim_ℂ U finite.

## Ideas to try
- **Polarization** (the paper's proof; to formalize as Approach B later): restrict q to an irreducible U ⊆ V_ℂ and compare it with the Hermitian form
  from Deligne. This gives an antilinear σ: U → U with σ² a scalar (Schur), and the sign of the scalar
  should separate real from quaternionic type. Needs positivity information that the black box
  does not provide yet.

## Dead ends
(none yet)
