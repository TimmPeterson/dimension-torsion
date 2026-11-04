import DimTor.Lie.pTor.PrimeCoefficients
import Mathlib.Data.ZMod.Basic

/-! # Nonvanishing of the explicit detecting scalar -/

namespace DimTor.Lie.pTor

/-- The final character value survives in the cyclic group with one more
power of `p` than its displayed valuation. -/
theorem prime_detection_scalar_ne_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p - 2).factorial : ZMod (p ^ (k + 1))) * (p : ZMod (p ^ (k + 1))) ^ k *
      ((p : ZMod (p ^ (k + 1))) ^ 2 - 1) ≠ 0 := by
  intro hz
  have hz' : ((((p : ℤ) ^ k *
      (((p - 2).factorial : ℤ) * ((p : ℤ) ^ 2 - 1)) : ℤ)) : ZMod (p ^ (k + 1))) = 0 := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub, Int.cast_one,
      mul_comm, mul_left_comm, mul_assoc] using hz
  have hd := (CharP.intCast_eq_zero_iff (ZMod (p ^ (k + 1))) (p ^ (k + 1)) _).mp hz'
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Int.natCast_pow, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k hpz)] at hd
  have hmod : ((((p - 2).factorial : ℤ) * ((p : ℤ) ^ 2 - 1) : ℤ) : ZMod p) = 0 :=
    (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hd
  have hf : ((p - 2).factorial : ZMod p) = 0 := by simpa using hmod
  exact (hp.coprime_iff_not_dvd.mp (prime_coprime_lift_scalar hp))
    ((ZMod.natCast_eq_zero_iff _ _).mp hf)

end DimTor.Lie.pTor
