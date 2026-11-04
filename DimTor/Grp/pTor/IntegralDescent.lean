import DimTor.Grp.pTor.PowerLinearization
import Mathlib.Data.Int.GCD

/-! # Integral descent from coprime multiples in the augmentation ideal -/

namespace DimTor.Grp.pTor

variable {A : Type*} [Ring A]

/-- Membership of two coprime multiples implies membership of the element itself. -/
theorem mem_ideal_of_coprime_nsmul_mem (I : Ideal A) {x : A} {m n : ℕ}
    (h : m.Coprime n) (hm : m • x ∈ I) (hn : n • x ∈ I) : x ∈ I := by
  have he : (m.gcdA n) * (m : ℤ) + (m.gcdB n) * (n : ℤ) = 1 := by
    rw [mul_comm (m.gcdA n), mul_comm (m.gcdB n), ← Nat.gcd_eq_gcd_ab,
      h.gcd_eq_one, Nat.cast_one]
  have hx := I.toAddSubgroup.add_mem (I.toAddSubgroup.zsmul_mem hm (m.gcdA n))
    (I.toAddSubgroup.zsmul_mem hn (m.gcdB n))
  have hid : (m.gcdA n) • (m • x) + (m.gcdB n) • (n • x) = x := by
    rw [← natCast_zsmul x m, ← natCast_zsmul x n,
      ← mul_smul, ← mul_smul, ← add_smul, he, one_smul]
  rwa [hid] at hx

variable {G : Type*} [Group G]

/-- The square-zero part of a group-ring element turns a group power into a scalar multiple. -/
theorem nsmul_sub_one_mem_of_pow_mem {n k m : ℕ} {g : G}
    (hg : g ∈ dimensionSubgroup ℤ G k) (hkn : n ≤ k + k)
    (hpow : g ^ m ∈ dimensionSubgroup ℤ G n) :
    m • (MonoidAlgebra.of ℤ G g - 1) ∈ augmentationIdeal ℤ G ^ n := by
  rw [mem_dimensionSubgroup] at hg hpow
  have hsq : (MonoidAlgebra.of ℤ G g - 1) * (MonoidAlgebra.of ℤ G g - 1) ∈
      augmentationIdeal ℤ G ^ n := by
    apply (augmentationIdeal ℤ G).pow_le_pow_right hkn
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hg hg
  have hlin := pow_sub_one_sub_nsmul_mem (augmentationIdeal ℤ G ^ n)
    (MonoidAlgebra.of ℤ G g) hsq m
  rw [map_pow] at hpow
  have h := (augmentationIdeal ℤ G ^ n).sub_mem hpow hlin
  simpa only [sub_sub_cancel] using h

/-- This is the integral descent used after clearing denominators prime to the torsion order. -/
theorem mem_dimensionSubgroup_of_coprime_multiple {n k m s : ℕ} {g : G}
    (hg : g ∈ dimensionSubgroup ℤ G k) (hkn : n ≤ k + k)
    (hpow : g ^ m ∈ dimensionSubgroup ℤ G n) (hcoprime : m.Coprime s)
    (hs : s • (MonoidAlgebra.of ℤ G g - 1) ∈ augmentationIdeal ℤ G ^ n) :
    g ∈ dimensionSubgroup ℤ G n := by
  rw [mem_dimensionSubgroup]
  exact mem_ideal_of_coprime_nsmul_mem _ hcoprime
    (nsmul_sub_one_mem_of_pow_mem hg hkn hpow) hs

end DimTor.Grp.pTor
