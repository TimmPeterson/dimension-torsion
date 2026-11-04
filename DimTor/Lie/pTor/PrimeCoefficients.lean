import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Integral coefficients for the prime-degree Lie lift

The numerator `1 - (-1)^k * choose (p - 1) k` is divisible by the prime `p`.
The result is integral, so it can be used before evaluating the polynomial in
Lie rings with torsion.
-/

namespace DimTor.Lie.pTor

theorem prime_dvd_signed_choose_sub_one {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (p : ℤ) ∣ 1 - (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p := by omega
    have hdiv : (p : ℤ) ∣ (p.choose (k + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (Nat.succ_ne_zero k) hk
    have hpascal :
        ((p - 1).choose k : ℤ) + ((p - 1).choose (k + 1) : ℤ) =
          (p.choose (k + 1) : ℤ) := by
      have h := Nat.choose_succ_succ (p - 1) k
      simp only [Nat.succ_eq_add_one] at h
      rw [Nat.sub_add_cancel hp.pos] at h
      exact_mod_cast h.symm
    have h := dvd_add (ih hk') (dvd_mul_of_dvd_right hdiv ((-1 : ℤ) ^ k))
    convert h using 1
    rw [pow_succ]
    linear_combination (-1 : ℤ) ^ k * hpascal

/-- Division in the coefficient formula is exact. -/
theorem mul_prime_lift_coefficient {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (p : ℤ) * ((1 - (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ)) / p) =
      1 - (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) :=
  Int.mul_ediv_cancel' (prime_dvd_signed_choose_sub_one hp hk)

/-- The scalar appearing in the metabelian projection is a unit modulo `p`. -/
theorem prime_coprime_lift_scalar {p : ℕ} (hp : p.Prime) :
    p.Coprime (p - 2).factorial := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [hp.dvd_factorial]
  have := hp.two_le
  omega

end DimTor.Lie.pTor
