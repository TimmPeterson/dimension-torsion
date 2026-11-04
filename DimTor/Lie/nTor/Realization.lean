import DimTor.Lie.nTor.Presentation
import DimTor.Lie.nTor.DimensionWitness
import DimTor.Lie.nTor.OrderWitness

/-! # A dimension-factor element of the prescribed finite order -/

namespace DimTor.Lie.nTor.IntegralModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

def witness {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) : Ring c M :=
  (k + 1 : ℤ) ^ M • quotientMap c M (unscaled k)

theorem witness_annihilated {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) :
    (k + 1) • witness c M = 0 := by
  rw [witness, ← Nat.cast_smul_eq_nsmul ℤ]
  change (k + 1 : ℤ) • ((k + 1 : ℤ) ^ M • quotientMap c M (unscaled k)) = 0
  rw [smul_smul, ← pow_succ', ← map_smul]
  apply (quotientMap_eq_zero c M _).mpr
  exact (show multiples (Free k) ((k + 1 : ℤ) ^ (M + 1)) ≤ relations c M from le_sup_right)
    (smul_mem_multiples _ _)

theorem witness_value {k : ℕ}
    (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hc : ∀ a j, 0 < c a j)
    (hsep : ∀ ν : TupleRelation.Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0) :
    quotientCharacter c M hc hsep (witness (fun a => c a.1 a.2) M) =
      ((k + 1 : ℕ) : ZMod ((k + 1) ^ (M + 1))) ^ M := by
  rw [witness, map_smul]
  change (k + 1 : ℤ) ^ M •
    ((character (fun a => c a.1 a.2) (unscaled k) : ℤ) : ZMod ((k + 1) ^ (M + 1))) = _
  rw [character_unscaled]
  simp only [Int.cast_one, zsmul_eq_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Nat.cast_add, Nat.cast_one, mul_one]

theorem realize {k : ℕ}
    (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hc : ∀ a j, 0 < c a j) (hsum : ∀ a, (∑ j, c a j) = M)
    (hsep : ∀ ν : TupleRelation.Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0) :
    ∃ z : dimensionFactor ℤ (Ring (fun a => c a.1 a.2) M) (k + 1 + M),
      addOrderOf z = k + 1 := by
  let c' : Inputs k → ℕ := fun a => c a.1 a.2
  apply exists_order_of_dimension_witness (k + 1) (k + 1 + M) (witness c' M)
    (dimension_witness (quotientMap c' M) c M hsum
      (chain_relation c' M (fun a => hc a.1 a.2)))
    (by rw [witness_annihilated]; exact LieSubmodule.zero_mem _)
    (quotientCharacter c M hc hsep)
  · rw [lowerCentralSeries_eq_bot]
    exact bot_le
  · rw [witness_value]
    exact addOrderOf_power (k + 1) M (by omega)

end

end DimTor.Lie.nTor.IntegralModel
