import DimTor.Lie.pTor.PrimeCoefficients
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Nat.Choose.Sum

/-! # The integral associative expansion behind the prime-degree lift -/

namespace DimTor.Lie.pTor

open scoped BigOperators

universe u

variable {A : Type u} [Ring A]

/-- Iterated right bracketing in an associative ring has a binomial expansion. -/
theorem right_ad_pow_apply (x y : A) (n : ℕ) :
    ((-LieAlgebra.ad ℤ A x) ^ n) y =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((-x) ^ k * y * x ^ (n - k)) := by
  have had : -LieAlgebra.ad ℤ A x = LinearMap.mulLeft ℤ (-x) + LinearMap.mulRight ℤ x := by
    ext z
    simp [LieRing.of_associative_ring_bracket, sub_eq_add_neg, add_comm]
  rw [had, (LinearMap.commute_mulLeft_right (R := ℤ) (-x) x).add_pow n,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [Module.End.mul_apply, Module.End.natCast_apply, mul_assoc]
  simpa only [mul_assoc] using congrArg (fun z : A => z * (y * x ^ (n - k)))
    (Nat.cast_comm (n.choose k) ((-x) ^ k)).symm

/-- The same expansion with all scalar coefficients explicitly in `ℤ`. -/
theorem right_ad_pow_apply_int (x y : A) (n : ℕ) :
    ((-LieAlgebra.ad ℤ A x) ^ n) y =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • (x ^ k * y * x ^ (n - k)) := by
  rw [right_ad_pow_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_pow x k]
  simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_assoc]
  rw [← mul_assoc, Nat.cast_comm (n.choose k) ((-1 : A) ^ k)]
  simp only [mul_assoc]

/-- The prime-degree adjoint expansion differs from the unsigned sum by an integral
multiple of `p`. This identity can be evaluated even in rings with torsion. -/
theorem prime_right_ad_sub_sum (x y : A) {p : ℕ} (hp : p.Prime) :
    ((-LieAlgebra.ad ℤ A x) ^ (p - 1)) y -
        ∑ k ∈ Finset.range p, x ^ k * y * x ^ (p - 1 - k) =
      (p : ℤ) • ∑ k ∈ Finset.range p,
        (-((1 - (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ)) / p)) •
          (x ^ k * y * x ^ (p - 1 - k)) := by
  rw [right_ad_pow_apply_int, Nat.sub_add_cancel hp.pos,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < p := Finset.mem_range.mp hk
  rw [smul_smul, mul_neg, mul_prime_lift_coefficient hp hk']
  rw [neg_sub, sub_smul, one_smul]

end DimTor.Lie.pTor
