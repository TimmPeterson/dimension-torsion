import DimTor.Lie.pTor.WitnessDetection

/-! # Nonvanishing of the explicit dimension witness -/

namespace DimTor.Lie.pTor.Detector

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Seed.RankThree RootTable

set_option maxHeartbeats 800000 in
theorem freeWitness_value (n : ℕ) (hp : (n + 2).Prime) :
    freeCharacter n (Witness.freeWitness n hp) =
      (n.factorial : Value n) * (n + 2 : Value n) ^ (4 * width n + 1) *
        ((n + 2 : Value n) ^ 2 - 1) := by
  have hc (a : ℕ) (ha : a ≤ 4 * width n + 1) (t : Value n) :
      (n + 2 : Value n) ^ (4 * width n + 1 - a) *
          ((n.factorial : Value n) * ((n + 2 : Value n) ^ a * t)) =
        (n.factorial : Value n) * (n + 2 : Value n) ^ (4 * width n + 1) * t := by
    calc
      _ = (n.factorial : Value n) *
          ((n + 2 : Value n) ^ (4 * width n + 1 - a) * (n + 2 : Value n) ^ a) * t := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel ha]
  have hr (r : Fin (width n)) :
      (n + 2 : Value n) ^ (4 * width n + 1 - 2 * depth r) *
          ((n.factorial : Value n) * ((n + 2 : Value n) ^ (2 * depth r) *
            ((family n (some r)).trace : ℤ))) -
        (n + 2 : Value n) ^ (4 * width n + 1 - depth r) *
          (((n.factorial : Value n) * ((n + 2 : Value n) ^ depth r *
            ((family n (some r)).trace : ℤ))) +
            ((n.factorial : Value n) * ((n + 2 : Value n) ^ depth r *
              ((family n (some r)).trace : ℤ)))) =
      -((n.factorial : Value n) * (n + 2 : Value n) ^ (4 * width n + 1) *
        ((family n (some r)).trace : ℤ)) := by
    have hdepth := depth_le r
    rw [mul_add, hc (2 * depth r) (by omega), hc (depth r) (by omega)]
    ring
  have htrace : (((family n none).trace : ℤ) : Value n) -
      ∑ r : Fin (width n), (((family n (some r)).trace : ℤ) : Value n) =
        (n + 2 : Value n) ^ 2 - 1 := by
    simpa only [Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_add,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using
      congrArg (fun z : ℤ => (z : Value n)) (family_trace n)
  rw [Witness.freeWitness]
  simp only [map_add, map_sum, map_sub, map_smul, term_value_top, term_value_lower,
    term_value_mixed_left, term_value_mixed_right, zsmul_eq_mul,
    Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, hr]
  rw [← htrace, mul_sub, Finset.mul_sum, Finset.sum_neg_distrib]
  ring

theorem element_value (n : ℕ) (hp : (n + 2).Prime) :
    character n (Witness.element n hp) =
      (n.factorial : Value n) * (n + 2 : Value n) ^ (4 * width n + 1) *
        ((n + 2 : Value n) ^ 2 - 1) := by
  rw [Witness.element, character_quotientMap, freeWitness_value]

theorem element_ne_zero (n : ℕ) (hp : (n + 2).Prime) : Witness.element n hp ≠ 0 := by
  intro h
  have hv : (n.factorial : Value n) * (n + 2 : Value n) ^ (4 * width n + 1) *
      ((n + 2 : Value n) ^ 2 - 1) = 0 := by
    rw [← element_value n hp, h, map_zero]
  have hn := prime_detection_scalar_ne_zero hp (4 * width n + 1)
  apply hn
  simpa only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat,
    show 4 * width n + 1 + 1 = 4 * width n + 2 by omega] using hv

end

end DimTor.Lie.pTor.Detector
