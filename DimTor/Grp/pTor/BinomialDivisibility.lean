import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Ring.Commute
import Mathlib.RingTheory.Ideal.Operations

/-! # No loss of prime divisibility below degree `p` -/

namespace DimTor.Grp.pTor

/-- Below the prime, every nonconstant binomial coefficient retains the full prime-power
divisibility of the exponent. -/
theorem prime_pow_dvd_choose_of_lt {p a m j : ℕ} (hp : p.Prime)
    (hm : p ^ a ∣ m) (hj : 0 < j) (hjp : j < p) : p ^ a ∣ m.choose j := by
  have hc : (p ^ a).Coprime j :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hjp)).pow_left a
  apply hc.dvd_of_dvd_mul_right
  cases m with
  | zero => simp [Nat.choose_eq_zero_of_lt hj]
  | succ m =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hm _

variable {A : Type*} [Ring A]

/-- A prime-power exponent becomes trivial below degree `p` when that scalar vanishes. -/
theorem one_add_pow_eq_one_of_prime_pow {p a m : ℕ} (hp : p.Prime)
    (hm : p ^ a ∣ m) (hscalar : (p ^ a : ℕ) • (1 : A) = 0)
    (x : A) (hx : x ^ p = 0) : (1 + x) ^ m = 1 := by
  have hcoeff (j : ℕ) (hj : 0 < j) (hjp : j < p) : (m.choose j : A) = 0 := by
    obtain ⟨k, hk⟩ := prime_pow_dvd_choose_of_lt hp hm hj hjp
    rw [hk, Nat.cast_mul]
    have he : (p ^ a : A) = 0 := by simpa only [nsmul_eq_mul, mul_one, Nat.cast_pow] using hscalar
    rw [Nat.cast_pow, he, zero_mul]
  rw [(Commute.one_left x).add_pow]
  simp only [one_pow, one_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j hj hjm
    have hjm' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases hdeg : p ≤ m - j
    · rw [pow_eq_zero_of_le hdeg hx, zero_mul]
    · rw [← Nat.choose_symm hjm', hcoeff (m - j) (by omega) (by omega), mul_zero]
  · intro hm'
    exact False.elim (hm' (Finset.mem_range.mpr (Nat.lt_succ_self m)))

end DimTor.Grp.pTor
