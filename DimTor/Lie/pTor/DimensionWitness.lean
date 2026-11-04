import DimTor.Lie.Definitions
import Mathlib.GroupTheory.OrderOfElement

/-! # Converting a dimension-subring witness into an element of prime order -/

namespace DimTor.Lie.pTor

universe u

variable {L : Type u} [LieRing L] {p n : ℕ}

/-- A dimension element whose coset is nonzero and killed by `p` has exact order `p`. -/
theorem exists_prime_order_of_dimension_witness (hp : p.Prime) (x : L)
    (hx : x ∈ dimensionSubring ℤ L n)
    (hpx : p • x ∈ LieModule.lowerCentralSeries ℤ L L (n - 1))
    (hne : x ∉ LieModule.lowerCentralSeries ℤ L L (n - 1)) :
    ∃ z : dimensionFactor ℤ L n, addOrderOf z = p := by
  letI : Fact p.Prime := ⟨hp⟩
  let I := LieIdeal.comap (dimensionSubring ℤ L n).incl
    (LieModule.lowerCentralSeries ℤ L L (n - 1))
  let q := I.toSubmodule.mkQ
  refine ⟨q ⟨x, hx⟩, addOrderOf_eq_prime ?_ ?_⟩
  · rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr hpx
  · intro h
    exact hne ((Submodule.Quotient.mk_eq_zero I.toSubmodule).mp h)

end DimTor.Lie.pTor
