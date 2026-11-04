import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Explicit roots for the detecting character

The character takes values modulo `p^(4κ+2)`. The formulas below give the
roots directly, avoiding a choice of roots in a finite cyclic group. They
work in any commutative ring in which the indicated power vanishes.
-/

namespace DimTor.Lie.pTor.RootTable

universe u

variable {R : Type u} [CommRing R] {κ : ℕ}

open scoped BigOperators

/-- Only columns with at most two lower inputs from a single block contribute. -/
inductive Column (I : Type*) where
  | top
  | one (i : I)
  | two (i : I)
  | other
  deriving DecidableEq

def depth (i : Fin κ) : ℕ := i.val + 1

theorem depth_pos (i : Fin κ) : 0 < depth i := Nat.succ_pos _

theorem depth_le (i : Fin κ) : depth i ≤ κ := i.isLt

theorem depth_injective : Function.Injective (depth : Fin κ → ℕ) := by
  intro i j h
  apply Fin.ext
  simpa [depth] using h

def columnPeriod : Column (Fin κ) → ℕ
  | .top => 3 * κ + 1
  | .one i | .two i => 3 * κ + 1 - 2 * depth i
  | .other => 0

def topValue (p : R) (q : Option (Fin κ) → R) : Column (Fin κ) → R
  | .top => p ^ (3 * κ + 1) * q none
  | .one i => p ^ (3 * κ + 1 + depth i) * q (some i)
  | .two i => p ^ (3 * κ + 1 + 2 * depth i) * q (some i)
  | .other => 0

def lowerValue (p : R) (q : Option (Fin κ) → R) (r : Fin κ) : Column (Fin κ) → R
  | .top => p ^ (3 * κ + 1 - depth r) * q (some r)
  | .one i => if i = r then p ^ (3 * κ + 1) * q (some r) else 0
  | .two _ | .other => 0

def rootValue (p : R) (q : Option (Fin κ) → R) (r : Fin κ) : Column (Fin κ) → R
  | .top => p ^ (κ + depth r) * (q (some r) - q none)
  | .one i => if depth i < depth r then
      -(p ^ (κ + depth i + depth r) * q (some i)) else 0
  | .two i => -(p ^ (κ + 2 * depth i + depth r) * q (some i))
  | .other => 0

/-- The mixed relation for the two alpha generators and their chosen root. -/
theorem mixed_relation (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (r : Fin κ) (c : Column (Fin κ)) :
    p ^ κ * lowerValue p q r c - p ^ (κ - depth r) * topValue p q c =
      p ^ (3 * κ + 1 - 2 * depth r) * rootValue p q r c := by
  have hr := depth_le r
  have hrpos := depth_pos r
  cases c with
  | top =>
      simp only [lowerValue, topValue, rootValue, mul_sub, ← mul_assoc, ← pow_add]
      have h₁ : κ + (3 * κ + 1 - depth r) =
          (3 * κ + 1 - 2 * depth r) + (κ + depth r) := by omega
      have h₂ : κ - depth r + (3 * κ + 1) =
          (3 * κ + 1 - 2 * depth r) + (κ + depth r) := by omega
      rw [h₁, h₂]
  | one i =>
      have hi := depth_le i
      have hipos := depth_pos i
      by_cases hir : i = r
      · subst i
        simp only [lowerValue, topValue, rootValue, lt_self_iff_false, ↓reduceIte,
          mul_zero, ← mul_assoc, ← pow_add]
        have he : κ - depth r + (3 * κ + 1 + depth r) = κ + (3 * κ + 1) := by omega
        rw [he, sub_self]
      · simp only [lowerValue, topValue, rootValue, if_neg hir, mul_zero, zero_sub]
        by_cases hlt : depth i < depth r
        · rw [if_pos hlt, mul_neg, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
          rw [show κ - depth r + (3 * κ + 1 + depth i) =
            (3 * κ + 1 - 2 * depth r) + (κ + depth i + depth r) by omega]
        · have hne : depth i ≠ depth r := fun h => hir (depth_injective h)
          rw [if_neg hlt, mul_zero, ← mul_assoc, ← pow_add]
          rw [pow_eq_zero_of_le (show 4 * κ + 2 ≤ κ - depth r +
            (3 * κ + 1 + depth i) by omega) hp, zero_mul, neg_zero]
  | two i =>
      have hi := depth_le i
      simp only [lowerValue, topValue, rootValue, mul_zero, zero_sub, mul_neg,
        ← mul_assoc, ← pow_add]
      rw [show κ - depth r + (3 * κ + 1 + 2 * depth i) =
        (3 * κ + 1 - 2 * depth r) + (κ + 2 * depth i + depth r) by omega]
  | other => simp [lowerValue, topValue, rootValue]

private theorem mul_power_eq_zero (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (m n : ℕ) (h : 4 * κ + 2 ≤ m + n) (a : R) :
    p ^ m * (p ^ n * a) = 0 := by
  rw [← mul_assoc, ← pow_add, pow_eq_zero_of_le h hp, zero_mul]

theorem top_column_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (c : Column (Fin κ)) :
    p ^ columnPeriod c * topValue p q c = 0 := by
  cases c with
  | top => exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
  | one i =>
      have hi := depth_le i
      exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
  | two i =>
      have hi := depth_le i
      exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
  | other => simp [topValue]

theorem lower_column_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (r : Fin κ) (c : Column (Fin κ)) :
    p ^ columnPeriod c * lowerValue p q r c = 0 := by
  have hr := depth_le r
  cases c with
  | top => exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
  | one i =>
      by_cases h : i = r
      · subst i
        simp only [lowerValue, ↓reduceIte]
        exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
      · simp [lowerValue, h]
  | two i => simp [lowerValue]
  | other => simp [lowerValue]

theorem root_column_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (r : Fin κ) (c : Column (Fin κ)) :
    p ^ columnPeriod c * rootValue p q r c = 0 := by
  have hr := depth_le r
  have hrpos := depth_pos r
  cases c with
  | top => exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
  | one i =>
      have hi := depth_le i
      by_cases h : depth i < depth r
      · rw [rootValue, if_pos h, mul_neg, neg_eq_zero]
        exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
      · simp [rootValue, h]
  | two i =>
      have hi := depth_le i
      rw [rootValue, mul_neg, neg_eq_zero]
      exact mul_power_eq_zero p hp _ _ (by dsimp [columnPeriod]; omega) _
  | other => simp [rootValue]

theorem top_generator_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (c : Column (Fin κ)) :
    p ^ (3 * κ + 1) * topValue p q c = 0 := by
  cases c with
  | top => exact mul_power_eq_zero p hp _ _ (by omega) _
  | one i => exact mul_power_eq_zero p hp _ _ (by omega) _
  | two i => exact mul_power_eq_zero p hp _ _ (by omega) _
  | other => simp [topValue]

theorem lower_generator_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (r : Fin κ) (c : Column (Fin κ)) :
    p ^ (3 * κ + 1) * lowerValue p q r c = 0 := by
  have hr := depth_le r
  cases c with
  | top => exact mul_power_eq_zero p hp _ _ (by omega) _
  | one i =>
      by_cases h : i = r
      · simp only [lowerValue, if_pos h]
        exact mul_power_eq_zero p hp _ _ (by omega) _
      · simp [lowerValue, h]
  | two i => simp [lowerValue]
  | other => simp [lowerValue]

theorem root_generator_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : Option (Fin κ) → R) (r : Fin κ) (c : Column (Fin κ)) :
    p ^ (3 * κ + 1) * rootValue p q r c = 0 := by
  have hrpos := depth_pos r
  cases c with
  | top => exact mul_power_eq_zero p hp _ _ (by omega) _
  | one i =>
      by_cases h : depth i < depth r
      · rw [rootValue, if_pos h, mul_neg, neg_eq_zero]
        exact mul_power_eq_zero p hp _ _ (by omega) _
      · simp [rootValue, h]
  | two i =>
      rw [rootValue, mul_neg, neg_eq_zero]
      exact mul_power_eq_zero p hp _ _ (by omega) _
  | other => simp [rootValue]

private theorem power_product (p : R) (m n : ℕ) (a b : R) :
    p ^ m * a * (p ^ n * b) = p ^ (m + n) * (a * b) := by
  rw [pow_add]
  ring

/-- The top relations vanish by the seed contraction on top columns, and by
one additional positive depth on every other contributing column. -/
theorem top_relation {X : Type*} [Fintype X] (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : X → Option (Fin κ) → R) (a : X → R) (b : Fin κ → X → R) (z : R)
    (hq : (∑ i : X, a i * q i none) -
      ∑ r : Fin κ, ∑ i : X, b r i * q i (some r) = p * z)
    (c : Column (Fin κ)) :
    (∑ i : X, p ^ κ * a i * topValue p (q i) c) -
      ∑ r : Fin κ, ∑ i : X, p ^ (κ + depth r) * b r i * lowerValue p (q i) r c = 0 := by
  cases c with
  | top =>
      have h₁ : κ + (3 * κ + 1) = 4 * κ + 1 := by omega
      have h₂ (r : Fin κ) : κ + depth r + (3 * κ + 1 - depth r) = 4 * κ + 1 := by
        have hr := depth_le r
        omega
      simp only [topValue, lowerValue, power_product, h₁, h₂]
      simp_rw [← Finset.mul_sum]
      rw [← mul_sub, hq, ← mul_assoc, ← pow_succ,
        show 4 * κ + 1 + 1 = 4 * κ + 2 by omega, hp, zero_mul]
  | one j =>
      have hj := depth_pos j
      have htop (i : X) : p ^ κ * a i * topValue p (q i) (.one j) = 0 := by
        rw [topValue, power_product,
          pow_eq_zero_of_le (show 4 * κ + 2 ≤ κ + (3 * κ + 1 + depth j) by omega) hp,
          zero_mul]
      have hlower (r : Fin κ) (i : X) :
          p ^ (κ + depth r) * b r i * lowerValue p (q i) r (.one j) = 0 := by
        by_cases h : j = r
        · rw [lowerValue, if_pos h, power_product,
            pow_eq_zero_of_le (show 4 * κ + 2 ≤ κ + depth r + (3 * κ + 1) from
              by have hr := depth_pos r; omega) hp, zero_mul]
        · simp [lowerValue, h]
      simp only [htop, hlower, Finset.sum_const_zero, sub_self]
  | two j =>
      have hj := depth_pos j
      have htop (i : X) : p ^ κ * a i * topValue p (q i) (.two j) = 0 := by
        rw [topValue, power_product,
          pow_eq_zero_of_le (show 4 * κ + 2 ≤ κ + (3 * κ + 1 + 2 * depth j) by omega) hp,
          zero_mul]
      simp only [htop, lowerValue, mul_zero, Finset.sum_const_zero, sub_self]
  | other => simp [topValue, lowerValue]

end DimTor.Lie.pTor.RootTable
