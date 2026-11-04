import DimTor.Lie.Definitions
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Detecting the exact order of a dimension-factor class -/

namespace DimTor.Lie.nTor

universe u v

variable {L : Type u} [LieRing L]
variable {A : Type v} [AddCommGroup A]

/-- An annihilated dimension class has exact order if an additive character
vanishing on the lower central term detects that order. -/
theorem exists_order_of_dimension_witness (n m : ℕ) (x : L)
    (hx : x ∈ dimensionSubring ℤ L m)
    (hnx : n • x ∈ LieModule.lowerCentralSeries ℤ L L (m - 1))
    (χ : L →ₗ[ℤ] A)
    (hχ : (LieModule.lowerCentralSeries ℤ L L (m - 1)).toSubmodule ≤
      LinearMap.ker χ)
    (horder : addOrderOf (χ x) = n) :
    ∃ z : dimensionFactor ℤ L m, addOrderOf z = n := by
  let I := LieIdeal.comap (dimensionSubring ℤ L m).incl
    (LieModule.lowerCentralSeries ℤ L L (m - 1))
  let q := I.toSubmodule.mkQ
  let f := χ.comp (dimensionSubring ℤ L m).incl.toLinearMap
  have hf : I.toSubmodule ≤ LinearMap.ker f := fun _ hy => hχ hy
  let χq := I.toSubmodule.liftQ f hf
  let z := q ⟨x, hx⟩
  refine ⟨z, Nat.dvd_antisymm ?_ ?_⟩
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    change n • q ⟨x, hx⟩ = 0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr hnx
  · have hvalue : χq z = χ x := rfl
    rw [← horder, ← hvalue]
    exact addOrderOf_map_dvd χq.toAddMonoidHom z

/-- The top power of `n` modulo the next power has additive order `n`. -/
theorem addOrderOf_power (n k : ℕ) (hn : 0 < n) :
    addOrderOf ((n : ZMod (n ^ (k + 1))) ^ k) = n := by
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ hn.ne')]
  rw [pow_succ, Nat.gcd_eq_right (dvd_mul_right _ _)]
  exact Nat.mul_div_cancel_left _ (pow_pos hn k)

/-- Order one is represented by the zero class. -/
theorem exists_order_one_dimensionFactor :
    ∃ (L : Type) (_ : LieRing L) (m : ℕ),
      ∃ z : dimensionFactor ℤ L m, addOrderOf z = 1 := by
  exact ⟨ℤ, inferInstance, 1, 0, by simp⟩

end DimTor.Lie.nTor
