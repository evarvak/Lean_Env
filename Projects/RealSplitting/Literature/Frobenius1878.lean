import Mathlib

/-!
# Frobenius, "Über lineare Substitutionen und bilineare Formen" (1878)

G. Frobenius, J. reine angew. Math. 84 (1878), 1–63. The classification of finite-dimensional
associative real division algebras. (Not in Mathlib as of v4.37.1.)
-/

open scoped Quaternion

namespace RealSplitting

/-- [Frobenius 1878]. A finite-dimensional real division algebra is `ℝ`, `ℂ`, or `ℍ`. -/
axiom frobenius (D : Type) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ[ℝ])

end RealSplitting
