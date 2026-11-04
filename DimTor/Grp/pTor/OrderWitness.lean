import DimTor.Grp.Filtration
import DimTor.Grp.Naturality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center

/-! # Detecting prime order in a group dimension factor -/

namespace DimTor.Grp.pTor

universe u

variable {G : Type u} [Group G]

/-- A nontrivial dimension class annihilated by a prime has exactly that order. -/
theorem exists_prime_order_of_dimension_witness {p n : ℕ} (hp : p.Prime) (g : G)
    (hg : g ∈ dimensionSubgroup ℤ G n)
    (hpow : g ^ p ∈ lowerCentralSeries G (n - 1))
    (hne : g ∉ lowerCentralSeries G (n - 1)) :
    ∃ z : dimensionFactor ℤ G n, orderOf z = p := by
  letI : Fact p.Prime := ⟨hp⟩
  let N := (lowerCentralSeries G (n - 1)).comap (dimensionSubgroup ℤ G n).subtype
  let q := QuotientGroup.mk' N
  refine ⟨q ⟨g, hg⟩, orderOf_eq_prime ?_ ?_⟩
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hpow
  · intro hz
    exact hne ((QuotientGroup.eq_one_iff (N := N) ⟨g, hg⟩).mp hz)

/-- A central dimension witness whose lower-central multiples are divisible by `p`
gives a class of exact order `p` after imposing its `p`th power as a relation. -/
theorem exists_prime_order_of_central_witness {p n : ℕ} (hp : p.Prime) (g : G)
    (hg : g ∈ dimensionSubgroup ℤ G n) (hcentral : g ∈ Subgroup.center G)
    (hindex : ∀ k : ℤ, g ^ k ∈ lowerCentralSeries G (n - 1) → (p : ℤ) ∣ k) :
    ∃ (H : Type u) (_ : Group H), ∃ z : dimensionFactor ℤ H n, orderOf z = p := by
  let N := Subgroup.zpowers (g ^ p)
  have hN : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr ((Subgroup.center G).pow_mem hcentral p)
  letI : N.Normal := ⟨fun a ha b => by
    rw [Subgroup.mem_center_iff.mp (hN ha) b, mul_assoc, mul_inv_cancel, mul_one]
    exact ha⟩
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hpow : q g ^ p = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hne : q g ∉ lowerCentralSeries (G ⧸ N) (n - 1) := by
    intro h
    rw [← lowerCentralSeries_map_eq q (QuotientGroup.mk'_surjective N) (n - 1)] at h
    obtain ⟨x, hx, hxq⟩ := h
    obtain ⟨z, hz, hmul⟩ := (QuotientGroup.mk'_eq_mk' N).mp hxq
    obtain ⟨k, rfl⟩ := hz
    have he : x = g ^ (1 - (p : ℤ) * k) := by
      calc
        x = g * ((g ^ p) ^ k)⁻¹ := eq_mul_inv_of_mul_eq hmul
        _ = g ^ (1 - (p : ℤ) * k) := by
          rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast]
    rw [he] at hx
    have hdiv := hindex _ hx
    have hdiv' : (p : ℤ) ∣ 1 := by
      have hsum := dvd_add hdiv (dvd_mul_right (p : ℤ) k)
      simpa only [sub_add_cancel] using hsum
    exact hp.not_dvd_one (by exact_mod_cast hdiv')
  refine ⟨G ⧸ N, inferInstance, ?_⟩
  apply exists_prime_order_of_dimension_witness hp (q g) (map_mem_dimensionSubgroup q hg)
  · rw [hpow]
    exact Subgroup.one_mem _
  · exact hne

end DimTor.Grp.pTor
