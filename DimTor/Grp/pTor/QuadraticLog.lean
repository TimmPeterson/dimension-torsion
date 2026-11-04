import DimTor.Grp.pTor.LeadingTerm
import DimTor.Grp.pTor.PowerLinearization
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! # The integral quadratic logarithm

`logTwice x` is twice the degree-two logarithm. Even powers allow the factor two
to be removed integrally, which is needed at the prime two.
-/

namespace DimTor.Grp.pTor

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A]

def logTwice (x : A) : A := (2 : ℕ) • (x - 1) - (x - 1) ^ 2

@[simp]
theorem logTwice_one : logTwice (1 : A) = 0 := by simp [logTwice]

theorem one_add_pow_of_cube_eq_zero (x : A) (hx : x ^ 3 = 0) (m : ℕ) :
    (1 + x) ^ m = 1 + m • x + m.choose 2 • x ^ 2 := by
  have hcube : x ^ 2 * x = 0 := by simpa only [pow_succ] using hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hcube,
      ← pow_two, nsmul_zero, add_zero, add_nsmul, one_nsmul]
    abel

theorem pow_sub_one_sub_linear_sub_quadratic_mem (I : Ideal A) [I.IsTwoSided]
    (x : A) (hx : x - 1 ∈ I) (m : ℕ) :
    x ^ m - 1 - m • (x - 1) - m.choose 2 • (x - 1) ^ 2 ∈ I ^ 3 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sub, map_pow, map_one, map_nsmul]
  have hcube : (Ideal.Quotient.mk (I ^ 3) x - 1) ^ 3 = 0 := by
    simpa only [map_pow, map_sub, map_one] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (I.pow_mem_pow hx 3))
  have he := one_add_pow_of_cube_eq_zero (Ideal.Quotient.mk (I ^ 3) x - 1) hcube m
  have hc : (1 : A ⧸ I ^ 3) + (Ideal.Quotient.mk (I ^ 3) x - 1) =
      Ideal.Quotient.mk (I ^ 3) x := by abel
  rw [hc] at he
  rw [he]
  abel

private theorem choose_even_two_add (k : ℕ) : (2 * k).choose 2 + k = 2 * k * k := by
  have hc : (2 * k).choose 2 = k * (2 * k - 1) := by
    simp [Nat.choose_two_right, Nat.mul_assoc]
  rw [hc]
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ring

/-- An even power in the third ideal power gives the ordinary quadratic logarithm
with all denominators already cleared. -/
theorem half_even_power_logTwice_mem (I : Ideal A) [I.IsTwoSided] (x : A)
    (hx : x - 1 ∈ I) (k : ℕ) (hpow : x ^ (2 * k) - 1 ∈ I ^ 3) :
    k • logTwice x ∈ I ^ 3 := by
  have hlin := pow_sub_one_sub_nsmul_mem (I ^ 2) x
    (by simpa only [pow_two] using I.pow_mem_pow hx 2) (2 * k)
  have hm : (2 * k) • (x - 1) ∈ I ^ 2 := by
    have h := (I ^ 2).sub_mem (I.pow_le_pow_right (by decide : 2 ≤ 3) hpow) hlin
    simpa only [sub_sub_cancel] using h
  have hprod : (2 * k * k) • (x - 1) ^ 2 ∈ I ^ 3 := by
    have h := mul_mem_ideal_pow I
      (show k • (x - 1) ∈ I ^ 1 by
        simpa only [Submodule.pow_one] using I.toAddSubgroup.nsmul_mem hx k) hm
    have he : (k • (x - 1)) * ((2 * k) • (x - 1)) = (2 * k * k) • (x - 1) ^ 2 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
      congr 1
      ring
    rwa [he] at h
  have hquad := pow_sub_one_sub_linear_sub_quadratic_mem I x hx (2 * k)
  have h := (I ^ 3).sub_mem ((I ^ 3).sub_mem hpow hquad) hprod
  have he : x ^ (2 * k) - 1 -
      (x ^ (2 * k) - 1 - (2 * k) • (x - 1) - (2 * k).choose 2 • (x - 1) ^ 2) -
        (2 * k * k) • (x - 1) ^ 2 = k • logTwice x := by
    rw [← choose_even_two_add k, add_nsmul]
    simp only [logTwice, smul_sub, smul_smul, Nat.mul_comm 2 k]
    abel
  rwa [he] at h

/-- Without a parity assumption the doubled logarithm still lies in the third ideal power. -/
theorem power_logTwice_mem (I : Ideal A) [I.IsTwoSided] (x : A)
    (hx : x - 1 ∈ I) (m : ℕ) (hpow : x ^ m - 1 ∈ I ^ 3) :
    m • logTwice x ∈ I ^ 3 := by
  apply half_even_power_logTwice_mem I x hx m
  have h := (I ^ 3).mul_mem_right (x ^ m + 1) hpow
  have he : x ^ (2 * m) - 1 = (x ^ m - 1) * (x ^ m + 1) := by
    rw [Nat.mul_comm 2 m, pow_mul, pow_two]
    noncomm_ring
  rwa [← he] at h

/-- The quadratic logarithm of a product has exactly the leading commutator correction. -/
theorem logTwice_mul_sub_mem (I : Ideal A) [I.IsTwoSided] (x y : A)
    (hx : x - 1 ∈ I) (hy : y - 1 ∈ I) :
    logTwice (x * y) - logTwice x - logTwice y - ⁅x - 1, y - 1⁆ ∈ I ^ 3 := by
  have hx' : x - 1 ∈ I ^ 1 := by simpa only [Submodule.pow_one] using hx
  have hy' : y - 1 ∈ I ^ 1 := by simpa only [Submodule.pow_one] using hy
  have hxy : (x - 1) * (y - 1) ∈ I ^ 2 := mul_mem_ideal_pow I hx' hy'
  have hxy' : (x - 1) * (y - 1) ∈ I ^ 1 := I.pow_le_pow_right (by decide) hxy
  have h := (I ^ 3).neg_mem ((I ^ 3).add_mem ((I ^ 3).add_mem ((I ^ 3).add_mem
    ((I ^ 3).add_mem (mul_mem_ideal_pow I hx' hxy) (mul_mem_ideal_pow I hxy hx'))
      (mul_mem_ideal_pow I hy' hxy)) (mul_mem_ideal_pow I hxy hy'))
        (mul_mem_ideal_pow I hxy hxy'))
  have he : logTwice (x * y) - logTwice x - logTwice y - ⁅x - 1, y - 1⁆ =
      -((x - 1) * ((x - 1) * (y - 1)) + ((x - 1) * (y - 1)) * (x - 1) +
        (y - 1) * ((x - 1) * (y - 1)) + ((x - 1) * (y - 1)) * (y - 1) +
          ((x - 1) * (y - 1)) * ((x - 1) * (y - 1))) := by
    simp only [logTwice, two_nsmul, pow_two, LieRing.of_associative_ring_bracket]
    noncomm_ring
  rwa [he]

theorem pow_sub_one_mem (I : Ideal A) [I.IsTwoSided] (x : A)
    (hx : x - 1 ∈ I) (m : ℕ) : x ^ m - 1 ∈ I := by
  rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_pow,
    (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hx, one_pow]

theorem logTwice_pow_sub_nsmul_mem (I : Ideal A) [I.IsTwoSided] (x : A)
    (hx : x - 1 ∈ I) (m : ℕ) : logTwice (x ^ m) - m • logTwice x ∈ I ^ 3 := by
  induction m with
  | zero => simp [logTwice]
  | succ m ih =>
    have hcomm : ⁅x ^ m - 1, x - 1⁆ = 0 := by
      change (x ^ m - 1) * (x - 1) - (x - 1) * (x ^ m - 1) = 0
      have hc : x ^ m * x = x * x ^ m := (pow_succ x m).symm.trans (pow_succ' x m)
      calc
        _ = x ^ m * x - x * x ^ m := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hc
    have h := logTwice_mul_sub_mem I (x ^ m) x (pow_sub_one_mem I x hx m) hx
    rw [hcomm, sub_zero] at h
    have hs := (I ^ 3).add_mem h ih
    have he : logTwice (x ^ m * x) - logTwice (x ^ m) - logTwice x +
        (logTwice (x ^ m) - m • logTwice x) = logTwice (x ^ (m + 1)) - (m + 1) • logTwice x := by
      rw [pow_succ, add_nsmul, one_nsmul]
      abel
    rwa [he] at hs

theorem mul_sub_one_mem (I : Ideal A) [I.IsTwoSided] (x y : A)
    (hx : x - 1 ∈ I) (hy : y - 1 ∈ I) : x * y - 1 ∈ I := by
  have he : x * y - 1 = (x - 1) * y + (y - 1) := by noncomm_ring
  rw [he]
  exact I.add_mem (I.mul_mem_right y hx) hy

/-- Palindromic multiplication cancels the quadratic commutator correction. -/
theorem logTwice_sandwich_sub_mem (I : Ideal A) [I.IsTwoSided] (x y : A)
    (hx : x - 1 ∈ I) (hy : y - 1 ∈ I) :
    logTwice (x * y * x) - (2 : ℕ) • logTwice x - logTwice y ∈ I ^ 3 := by
  have ha := logTwice_mul_sub_mem I x y hx hy
  have hb := logTwice_mul_sub_mem I (x * y) x (mul_sub_one_mem I x y hx hy) hx
  have hx' : x - 1 ∈ I ^ 1 := by simpa only [Submodule.pow_one] using hx
  have hy' : y - 1 ∈ I ^ 1 := by simpa only [Submodule.pow_one] using hy
  have hc := lie_mem_ideal_pow I (mul_mem_ideal_pow I hx' hy') hx'
  have h := (I ^ 3).add_mem ((I ^ 3).add_mem hb ha) hc
  have he : (logTwice (x * y * x) - logTwice (x * y) - logTwice x - ⁅x * y - 1, x - 1⁆) +
      (logTwice (x * y) - logTwice x - logTwice y - ⁅x - 1, y - 1⁆) +
        ⁅(x - 1) * (y - 1), x - 1⁆ =
          logTwice (x * y * x) - (2 : ℕ) • logTwice x - logTwice y := by
    simp only [two_nsmul, LieRing.of_associative_ring_bracket]
    noncomm_ring
  rwa [he] at h

section Group

variable {G : Type*} [Group G]

theorem logTwice_inv_add_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : G) : logTwice (f g⁻¹) + logTwice (f g) ∈ I ^ 3 := by
  have hleft : f g * f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hright : f g⁻¹ * f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hcomm : ⁅f g - 1, f g⁻¹ - 1⁆ = 0 := by
    change (f g - 1) * (f g⁻¹ - 1) - (f g⁻¹ - 1) * (f g - 1) = 0
    calc
      _ = f g * f g⁻¹ - f g⁻¹ * f g := by noncomm_ring
      _ = 0 := by rw [hleft, hright, sub_self]
  have h := logTwice_mul_sub_mem I (f g) (f g⁻¹) (hf g) (hf g⁻¹)
  rw [hleft, logTwice_one, hcomm, sub_zero] at h
  have hneg := (I ^ 3).neg_mem h
  convert hneg using 1
  abel

theorem logTwice_zpow_sub_zsmul_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : G) (m : ℤ) :
    logTwice (f (g ^ m)) - m • logTwice (f g) ∈ I ^ 3 := by
  cases m with
  | ofNat n =>
    change logTwice (f (g ^ (n : ℤ))) - (n : ℤ) • logTwice (f g) ∈ I ^ 3
    simpa only [zpow_natCast, map_pow, natCast_zsmul] using
      logTwice_pow_sub_nsmul_mem I (f g) (hf g) n
  | negSucc n =>
    have hi := logTwice_inv_add_mem f I hf (g ^ (n + 1))
    have hp := logTwice_pow_sub_nsmul_mem I (f g) (hf g) (n + 1)
    rw [map_pow] at hi
    have h := (I ^ 3).sub_mem hi hp
    have he : (logTwice (f (g ^ (n + 1))⁻¹) + logTwice (f g ^ (n + 1))) -
        (logTwice (f g ^ (n + 1)) - (n + 1) • logTwice (f g)) =
          logTwice (f (g ^ Int.negSucc n)) - Int.negSucc n • logTwice (f g) := by
      simp only [zpow_negSucc, negSucc_zsmul]
      abel
    rwa [he] at h

end Group

end DimTor.Grp.pTor
