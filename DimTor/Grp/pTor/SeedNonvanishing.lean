import DimTor.Grp.pTor.SeedDetection
import DimTor.Grp.pTor.OrderWitness

/-! # The central dimension witness has a nonzero prime-order image -/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters

theorem dimension_lift_index (n : ℕ) (hp : (n + 2).Prime) (g : FreeGroup (Input n))
    (hv : Magnus.valueMap ℤ (Input n) (n + 2) g = 1 +
      TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (expansion (polynomial n hp)))
    (k : ℤ)
    (hk : (groupMap n (scaleParameter n) g ^ (2 * scaleParameter n) ^ 4) ^ k ∈
      lowerCentralSeries (TransferGroup n) (n + 3)) : (n + 2 : ℤ) ∣ k := by
  let e := (2 * scaleParameter n) ^ 4
  have hg : groupMap n (scaleParameter n) (g ^ ((e : ℤ) * k)) ∈
      lowerCentralSeries (TransferGroup n) (n + 3) := by
    simpa only [zpow_mul, zpow_natCast, map_zpow, map_pow] using hk
  have hd := oldWord_lowerCentral_character_dvd n hp (g ^ ((e : ℤ) * k)) hg
  have hv' : Magnus.valueMap ℤ (Input n) (n + 2) g - 1 =
      TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (expansion (polynomial n hp)) := by
    rw [hv, add_sub_cancel_left]
  have hsq : (Magnus.valueMap ℤ (Input n) (n + 2) g - 1) *
      (Magnus.valueMap ℤ (Input n) (n + 2) g - 1) = 0 := by
    rw [hv']
    exact TopDegree.quotientMap_mul_eq_zero (Input n) (n + 2) (by omega)
      (TopDegree.expansion_mem_degreeIdeal _ _ (polynomial_degree n hp))
      (TopDegree.expansion_mem_degreeIdeal _ _ (polynomial_degree n hp))
  rw [map_zpow_sub_one_of_square_zero _ g hsq, map_smul, hv',
    integerQuotientCharacter_polynomial, smul_eq_mul] at hd
  rw [mul_comm (e : ℤ) k] at hd
  apply (integerCharacter_scaled_dvd_iff n hp k).mp
  simpa only [e, Nat.cast_pow] using hd

theorem exists_prime_order_group (n : ℕ) (hp : (n + 2).Prime) :
    ∃ (G : Type) (_ : _root_.Group G), ∃ z : dimensionFactor ℤ G (n + 4), orderOf z = n + 2 := by
  obtain ⟨g, hg, hv, hd⟩ := exists_dimension_lift n (scaleParameter n) hp
  apply exists_prime_order_of_central_witness hp
    (groupMap n (scaleParameter n) g ^ (2 * scaleParameter n) ^ 4) hd
  · exact (Subgroup.center _).pow_mem (groupMap_mem_center n (scaleParameter n) hg) _
  · intro k hk
    exact dimension_lift_index n hp g hv k (by
      simpa only [show n + 4 - 1 = n + 3 by omega] using hk)

end

end DimTor.Grp.pTor.SeedPolynomial
