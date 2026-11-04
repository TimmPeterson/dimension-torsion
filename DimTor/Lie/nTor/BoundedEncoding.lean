import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! # Separating bounded vectors by positive integer weights -/

namespace DimTor.Lie.nTor

open scoped BigOperators

/-- Positional notation is injective on vectors of digits smaller than its base. -/
theorem sum_powers_injective (b k : ℕ) (hb : 0 < b)
    (f g : Fin k → ℕ) (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (h : (∑ i, f i * b ^ (i : ℕ)) = ∑ i, g i * b ^ (i : ℕ)) : f = g := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have he (a : Fin (k + 1) → ℕ) :
        (∑ i, a i * b ^ (i : ℕ)) = a 0 + b * ∑ i : Fin k, a i.succ * b ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he f, he g] at h
    have hzero : f 0 = g 0 := by
      have hm := congrArg (fun a => a % b) h
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod,
        add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using hm
    have htail : (∑ i : Fin k, f i.succ * b ^ (i : ℕ)) =
        ∑ i : Fin k, g i.succ * b ^ (i : ℕ) := by
      rw [hzero] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have hi := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    exact Fin.cases hzero (fun j => congrFun hi j) i

/-- A finite family of bounded natural coefficients can be recovered from a
single weighted sum. No bound on the sizes of the weights is required. -/
theorem exists_positive_separating_weights (I : Type*) [Fintype I] (n : ℕ) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧
      ∀ f g : I → ℕ, (∀ i, f i ≤ n) → (∀ i, g i ≤ n) →
        (∑ i, f i * w i) = (∑ i, g i * w i) → f = g := by
  let e := Fintype.equivFin I
  refine ⟨fun i => (n + 1) ^ (e i : ℕ), fun i => pow_pos (by omega) _, ?_⟩
  intro f g hf hg h
  have he (a : I → ℕ) :
      (∑ i : Fin (Fintype.card I), a (e.symm i) * (n + 1) ^ (i : ℕ)) =
        ∑ i : I, a i * (n + 1) ^ (e i : ℕ) := by
    simpa only [Equiv.apply_symm_apply] using
      e.symm.sum_comp (fun i => a i * (n + 1) ^ (e i : ℕ))
  have h' := sum_powers_injective (n + 1) (Fintype.card I) (by omega)
    (fun i => f (e.symm i)) (fun i => g (e.symm i))
    (fun i => Nat.lt_succ_of_le (hf _)) (fun i => Nat.lt_succ_of_le (hg _))
    (by rw [he f, he g]; exact h)
  funext i
  simpa only [Equiv.symm_apply_apply] using congrFun h' (e i)

end DimTor.Lie.nTor
