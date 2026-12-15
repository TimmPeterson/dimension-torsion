import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.List.MinMax
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Ring

/-!
# Integral coefficients through the penultimate degree

If the positive integers `h₁ ≥ ⋯ ≥ hₖ` sum to at most `s`, each `i * hᵢ` is at
most `s`. Their product is exactly the denominator `k! * ∏ hᵢ`. We implement
the argument by removing a minimum at each step, without sorting the factors
of any noncommutative product.
-/

namespace DimTor.Grp.Bound

noncomputable section

open Finset

/-- The least common multiple of `1, …, s`, with value 1 for `s = 0`. -/
def bound (s : ℕ) := (Icc 1 s).lcm id

theorem dvd_bound {s a : ℕ} (ha : 0 < a) (hle : a ≤ s) : a ∣ bound s :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨ha, hle⟩)

@[simp] theorem bound_zero : bound 0 = 1 := by simp [bound]

theorem bound_pos (s : ℕ) : 0 < bound s :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ hi => Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)

theorem bound_succ (s : ℕ) : bound (s + 1) = Nat.lcm (s + 1) (bound s) := by
  have he : insert (s + 1) (Finset.Icc 1 s) = Finset.Icc 1 (s + 1) :=
    Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := s) (Nat.succ_pos _)
  rw [bound, ← he, Finset.lcm_insert, lcm_eq_nat_lcm]
  rfl

/-- Every nontrivial prime power dividing the lcm is already in its defining interval. -/
theorem prime_pow_le_of_dvd_bound {s p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : p ^ a ∣ bound s) : p ^ a ≤ s := by
  induction s with
  | zero =>
    rw [hp.pow_dvd_iff_le_factorization (bound_pos 0).ne', bound_zero,
      Nat.factorization_one, Finsupp.zero_apply] at h
    exact (ha.not_ge h).elim
  | succ s ih =>
    rw [hp.pow_dvd_iff_le_factorization (bound_pos _).ne', bound_succ,
      Nat.factorization_lcm (Nat.succ_ne_zero _) (bound_pos _).ne', Finsupp.sup_apply,
      le_sup_iff, ← hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _),
      ← hp.pow_dvd_iff_le_factorization (bound_pos _).ne'] at h
    exact h.elim (Nat.le_of_dvd (Nat.succ_pos _)) fun h' => (ih h').trans (Nat.le_succ _)

private theorem length_mul_le_sum {a : ℕ} {l : List ℕ} (h : ∀ i ∈ l, a ≤ i) :
    l.length * a ≤ l.sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Clear all logarithm and exponential denominators of total degree at most `s`. -/
theorem denominator_dvd {s : ℕ} (l : List ℕ) (hpos : ∀ i ∈ l, 0 < i) (hs : l.sum ≤ s) :
    l.length.factorial * l.prod ∣ bound s ^ l.length := by
  by_cases he : l = []
  · simp [he]
  let a := l.min he
  have ha : a ∈ l := List.min_mem he
  have hlen : 0 < l.length := List.length_pos_iff.mpr he
  have hm : l.length * a ∣ bound s :=
    dvd_bound (Nat.mul_pos hlen (hpos _ ha))
      ((length_mul_le_sum (l := l) (fun i hi => List.min_le_of_mem hi)).trans hs)
  have heq : l.length = (l.erase a).length + 1 := by rw [List.length_erase_of_mem ha]; omega
  have hs' := List.sum_erase ha
  have hrec := denominator_dvd (s := s) (l.erase a)
    (fun i hi => hpos i (List.mem_of_mem_erase hi)) (by omega)
  rw [← List.prod_erase ha, heq, Nat.factorial_succ, pow_succ']
  rw [heq] at hm
  convert mul_dvd_mul hm hrec using 1
  ring
termination_by l.length
decreasing_by rw [List.length_erase_of_mem ha]; omega

end

end DimTor.Grp.Bound
