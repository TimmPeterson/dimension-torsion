import DimTor.Lie.pTor.WitnessDimension
import DimTor.Lie.pTor.WitnessNonzero
import DimTor.Lie.pTor.DimensionWitness

/-! # Prime torsion in Lie dimension factors -/

namespace DimTor.Lie.pTor

/-- Every prime occurs as the order of an element in the `(p + 2)`-nd
dimension factor of a Lie ring. -/
theorem exists_prime_order_dimensionFactor (p : ℕ) (hp : p.Prime) :
    ∃ (L : Type) (_ : LieRing L), ∃ z : dimensionFactor ℤ L (p + 2), addOrderOf z = p := by
  have hn : p - 2 + 2 = p := Nat.sub_add_cancel hp.two_le
  have hprime : (p - 2 + 2).Prime := hn.symm ▸ hp
  refine ⟨Witness.Example (p - 2), inferInstance, ?_⟩
  obtain ⟨hd, hz⟩ := Witness.element_dimension_and_multiple (p - 2) hprime
  apply exists_prime_order_of_dimension_witness hp (Witness.element (p - 2) hprime)
  · simpa only [show p - 2 + 4 = p + 2 by omega] using hd
  · have hzero : p • Witness.element (p - 2) hprime = 0 := by
      simpa only [hn] using hz
    rw [hzero]
    exact LieSubmodule.zero_mem _
  · have hbot : LieModule.lowerCentralSeries ℤ (Witness.Example (p - 2))
        (Witness.Example (p - 2)) (p + 2 - 1) = ⊥ := by
      rw [show p + 2 - 1 = p - 2 + 2 + 1 by omega]
      exact Witness.lowerCentralSeries_eq_bot (p - 2)
    rw [hbot]
    exact Detector.element_ne_zero (p - 2) hprime

end DimTor.Lie.pTor
