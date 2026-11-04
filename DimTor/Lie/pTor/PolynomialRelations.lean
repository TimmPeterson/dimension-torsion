import DimTor.Lie.pTor.Seed.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Applying coefficientwise relations to a polynomial pairing -/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v w w'

variable {R : Type u} [CommRing R] {X : Type v}
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type w'} [AddCommGroup N] [Module R N]

/-- Any bilinear polynomial pairing respects relations in every monomial
coefficient. This is used to cancel the top rows of the tensor witness. -/
theorem sum_polynomial_pairing_eq_of_coeff {I J : Type*} [Fintype I] [Fintype J]
    (H : MvPolynomial X R →ₗ[R] M →ₗ[R] N)
    (P : I → MvPolynomial X R) (x : I → M) (Q : J → MvPolynomial X R) (y : J → M)
    (h : ∀ d : X →₀ ℕ, (∑ i : I, (P i).coeff d • x i) = ∑ j : J, (Q j).coeff d • y j) :
    (∑ i : I, H (P i) (x i)) = ∑ j : J, H (Q j) (y j) := by
  classical
  let V (z : M) : MvPolynomial X R →ₗ[R] ((X →₀ ℕ) →₀ M) :=
    Finsupp.mapRange.linearMap (LinearMap.id.smulRight z)
  let E : ((X →₀ ℕ) →₀ M) →ₗ[R] N :=
    Finsupp.lsum R (fun d => H (MvPolynomial.monomial d 1))
  have hE (P : MvPolynomial X R) (z : M) : E (V z P) = H P z := by
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ, LinearMap.add_apply]
    | single d r =>
        have hsingle : (Finsupp.single d r : MvPolynomial X R) =
            r • MvPolynomial.monomial d 1 := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rfl
        change E (Finsupp.mapRange (fun r : R => r • z) (zero_smul R z)
          (Finsupp.single d r)) = _
        rw [Finsupp.mapRange_single]
        simp only [E, Finsupp.lsum_single, map_smul]
        rw [hsingle, map_smul, LinearMap.smul_apply]
  have hV : (∑ i : I, V (x i) (P i)) = ∑ j : J, V (y j) (Q j) := by
    ext d
    simpa [V] using h d
  calc
    _ = ∑ i : I, E (V (x i) (P i)) := by simp only [hE]
    _ = E (∑ i : I, V (x i) (P i)) := (map_sum E _ _).symm
    _ = E (∑ j : J, V (y j) (Q j)) := by rw [hV]
    _ = _ := by simp only [map_sum, hE]

end

end DimTor.Lie.pTor
