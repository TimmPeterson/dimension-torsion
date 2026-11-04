import DimTor.Lie.nTor.BoundedEncoding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Costs that distinguish one complete tuple -/

namespace DimTor.Lie.nTor

open scoped BigOperators

/-- A finite collection of tuples admits positive costs such that a sum of at
most `k + 1` costs reaches their common total exactly for one complete tuple. -/
theorem exists_separating_tuple_costs (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    ∃ (c : I → Option (Fin k) → ℕ) (M : ℕ),
      0 < M ∧ (∀ a j, 0 < c a j) ∧ (∀ a, (∑ j, c a j) = M) ∧
      ∀ ν : I → Option (Fin k) → ℕ,
        (∑ a, ∑ j, ν a j) ≤ k + 1 →
        (∑ a, ∑ j, ν a j * c a j) = M →
        ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0 := by
  classical
  obtain ⟨w, hw, hinj⟩ := exists_positive_separating_weights (I × Fin k) (k + 1)
  let S := ∑ i : I × Fin k, w i
  let C := (k + 1) * S + 1
  let row (a : I) := ∑ j : Fin k, w (a, j)
  let c (a : I) : Option (Fin k) → ℕ
    | none => C - row a
    | some j => C + w (a, j)
  have hrow (a : I) : row a ≤ S := by
    change (∑ j : Fin k, w (a, j)) ≤ ∑ i : I × Fin k, w i
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (∑ j, w (i, j))) (Finset.mem_univ a)
  have hwS (i : I × Fin k) : w i ≤ S :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hSC : S < C := by dsimp [C]; nlinarith
  have hrc (a : I) : row a ≤ C := (hrow a).trans hSC.le
  have hc (a : I) (j : Option (Fin k)) : 0 < c a j := by
    cases j with
    | none => exact Nat.sub_pos_of_lt ((hrow a).trans_lt hSC)
    | some j => dsimp [c]; omega
  have hc_bound (a : I) (j : Option (Fin k)) : c a j ≤ C + S := by
    cases j with
    | none => exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    | some j => exact Nat.add_le_add_left (hwS (a, j)) C
  have hc_sum (a : I) : (∑ j, c a j) = (k + 1) * C := by
    simp only [Fintype.sum_option, c, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h := hrc a
    dsimp [row] at h ⊢
    rw [add_mul, one_mul]
    omega
  refine ⟨c, (k + 1) * C, Nat.mul_pos (by omega) (by omega), hc, hc_sum, ?_⟩
  intro ν hcount htotal
  let t := ∑ a, ∑ j, ν a j
  have hν (a : I) (j : Option (Fin k)) : ν a j ≤ k + 1 := by
    apply le_trans ?_ hcount
    exact (Finset.single_le_sum (fun l _ => Nat.zero_le (ν a l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun b _ => Nat.zero_le (∑ l, ν b l)) (Finset.mem_univ a))
  have hbound : (∑ a, ∑ j, ν a j * c a j) ≤ t * (C + S) := by
    calc
      _ ≤ ∑ a, ∑ j, ν a j * (C + S) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ =>
          Nat.mul_le_mul_left _ (hc_bound a j)
      _ = t * (C + S) := by simp only [t, Finset.sum_mul]
  have ht : t = k + 1 := by
    apply Nat.le_antisymm hcount
    apply Nat.le_of_not_gt
    intro hlt
    have hm := Nat.mul_le_mul_right (C + S) (Nat.succ_le_of_lt hlt)
    change (t + 1) * (C + S) ≤ (k + 1) * (C + S) at hm
    rw [htotal] at hbound
    have hC : C = (k + 1) * S + 1 := rfl
    nlinarith
  have he (a : I) :
      (∑ j, ν a j * c a j) + ν a none * row a =
        C * (∑ j, ν a j) + ∑ j : Fin k, ν a (some j) * w (a, j) := by
    simp only [Fintype.sum_option, c, Nat.mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have h := congrArg (ν a none * ·) (Nat.sub_add_cancel (hrc a))
    nlinarith
  have he_all :
      (∑ a, ∑ j, ν a j * c a j) + (∑ a, ν a none * row a) =
        C * t + ∑ a, ∑ j : Fin k, ν a (some j) * w (a, j) := by
    calc
      _ = ∑ a, ((∑ j, ν a j * c a j) + ν a none * row a) :=
        Finset.sum_add_distrib.symm
      _ = ∑ a, (C * (∑ j, ν a j) + ∑ j : Fin k, ν a (some j) * w (a, j)) :=
        Finset.sum_congr rfl (fun a _ => he a)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, t]
  rw [htotal, ht, Nat.mul_comm C (k + 1)] at he_all
  have hweighted : (∑ i : I × Fin k, ν i.1 (some i.2) * w i) =
      ∑ i : I × Fin k, ν i.1 none * w i := by
    simpa only [Fintype.sum_prod_type, row, Finset.mul_sum] using
      (Nat.add_left_cancel he_all).symm
  have hslots (a : I) (j : Option (Fin k)) : ν a j = ν a none := by
    cases j with
    | none => rfl
    | some j =>
      exact congrFun (hinj (fun i => ν i.1 (some i.2)) (fun i => ν i.1 none)
        (fun i => hν i.1 (some i.2)) (fun i => hν i.1 none) hweighted) (a, j)
  have hsum : (∑ a, ν a none) = 1 := by
    have heq : t = (k + 1) * ∑ a, ν a none := by
      calc
        _ = ∑ a, ∑ j : Option (Fin k), ν a none :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => hslots a j))
        _ = _ := by simp [Fintype.card_option, Finset.mul_sum]
    rw [ht] at heq
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1)
    simpa only [mul_one] using heq.symm
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ a, ν a none) ≠ 0)
  have hone : ν a₀ none = 1 := by
    have hle := Finset.single_le_sum (fun a _ => Nat.zero_le (ν a none)) (Finset.mem_univ a₀)
    rw [hsum] at hle
    omega
  refine ⟨a₀, ?_⟩
  intro a j
  rw [hslots a j]
  split_ifs with ha
  · simpa only [ha] using hone
  · have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({a₀, a} : Finset I) ⊆ Finset.univ from Finset.subset_univ _)
      (fun i _ _ => Nat.zero_le (ν i none))
    have hsum_pair : (∑ i ∈ ({a₀, a} : Finset I), ν i none) = 1 + ν a none := by
      simp [Ne.symm ha, hone]
    rw [hsum_pair, hsum] at hle
    omega

end DimTor.Lie.nTor
