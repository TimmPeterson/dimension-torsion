import DimTor.Grp.Filtration

/-! # Powers modulo a square-zero error -/

namespace DimTor.Grp.pTor

variable {A : Type*} [Ring A]

theorem one_add_pow_of_mul_self_eq_zero (x : A) (hx : x * x = 0) (m : ℕ) :
    (1 + x) ^ m = 1 + m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hx, nsmul_zero,
      add_zero, add_nsmul, one_nsmul]
    abel

/-- A power is its linear term whenever the square of the difference is in the ideal. -/
theorem pow_sub_one_sub_nsmul_mem (I : Ideal A) [I.IsTwoSided] (x : A)
    (hx : (x - 1) * (x - 1) ∈ I) (m : ℕ) :
    x ^ m - 1 - m • (x - 1) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sub, map_pow, map_one, map_nsmul]
  have hsq : (Ideal.Quotient.mk I x - 1) * (Ideal.Quotient.mk I x - 1) = 0 := by
    simpa only [map_mul, map_sub, map_one] using (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have he := one_add_pow_of_mul_self_eq_zero (Ideal.Quotient.mk I x - 1) hsq m
  have hcancel : 1 + (Ideal.Quotient.mk I x - 1) = Ideal.Quotient.mk I x := by abel
  rw [hcancel] at he
  rw [he]
  abel

/-- Integer powers are linear on a square-zero difference from one. -/
theorem map_zpow_sub_one_of_square_zero {G : Type*} [Group G] (f : G →* A) (g : G)
    (hg : (f g - 1) * (f g - 1) = 0) (m : ℤ) :
    f (g ^ m) - 1 = m • (f g - 1) := by
  have hcancel : 1 + (f g - 1) = f g := by abel
  have hinv : f g⁻¹ = 1 - (f g - 1) := by
    have hr : f g * (1 - (f g - 1)) = 1 := by
      calc
        _ = 1 - (f g - 1) * (f g - 1) := by noncomm_ring
        _ = 1 := by rw [hg, sub_zero]
    calc
      f g⁻¹ = f g⁻¹ * (f g * (1 - (f g - 1))) := by rw [hr, mul_one]
      _ = 1 - (f g - 1) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  cases m with
  | ofNat n =>
    change f (g ^ (n : ℤ)) - 1 = (n : ℤ) • (f g - 1)
    have he := one_add_pow_of_mul_self_eq_zero (f g - 1) hg n
    rw [hcancel] at he
    rw [zpow_natCast, map_pow, he, natCast_zsmul]
    abel
  | negSucc n =>
    have hneg : (-(f g - 1)) * (-(f g - 1)) = 0 := by simpa only [neg_mul_neg] using hg
    have he := one_add_pow_of_mul_self_eq_zero (-(f g - 1)) hneg (n + 1)
    rw [zpow_negSucc, ← inv_pow, map_pow, hinv, sub_eq_add_neg (1 : A), he, negSucc_zsmul,
      smul_neg]
    abel

theorem map_zpow_sub_one_sub_zsmul_mem {G : Type*} [Group G] (f : G →* A)
    (I : Ideal A) [I.IsTwoSided] (g : G)
    (hg : (f g - 1) * (f g - 1) ∈ I) (m : ℤ) :
    f (g ^ m) - 1 - m • (f g - 1) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sub, map_one, map_zsmul]
  have hsq : (Ideal.Quotient.mk I (f g) - 1) * (Ideal.Quotient.mk I (f g) - 1) = 0 := by
    simpa only [map_mul, map_sub, map_one] using Ideal.Quotient.eq_zero_iff_mem.mpr hg
  exact sub_eq_zero.mpr
    (map_zpow_sub_one_of_square_zero ((Ideal.Quotient.mk I).toMonoidHom.comp f) g hsq m)

end DimTor.Grp.pTor
