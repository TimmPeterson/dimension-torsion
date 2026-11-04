import DimTor.Lie.pTor.Seed.RankThree
import Mathlib.Data.Fintype.BigOperators

/-!
# The signed seed for the root presentation

Negate the first `xy` term and distinguish it from the remaining terms.
The top term minus the lower terms has trace `(n+2)^2-1` and contraction
divisible by `n+2` on every context of degree `n`.
-/

namespace DimTor.Lie.pTor.Seed.RankThree

noncomputable section

open scoped BigOperators

def topIndex (n : ℕ) : Fin 3 × Fin (n + 1) := (0, 0)

abbrev LowerIndex (n : ℕ) := {s : Fin 3 × Fin (n + 1) // s ≠ topIndex n}

def top (n : ℕ) : WedgePair (Fin 3) := (pair n (topIndex n)).negTerm

def lower (n : ℕ) (s : LowerIndex n) : WedgePair (Fin 3) := pair n s.val

theorem top_context_degree (n : ℕ) : (top n).context.sum (fun _ m => m) = n :=
  pair_context_degree n (topIndex n)

theorem lower_context_degree (n : ℕ) (s : LowerIndex n) :
    (lower n s).context.sum (fun _ m => m) = n :=
  pair_context_degree n s.val

theorem top_left_ne_right (n : ℕ) : (top n).left ≠ (top n).right :=
  pair_left_ne_right n (topIndex n)

theorem lower_left_ne_right (n : ℕ) (s : LowerIndex n) :
    (lower n s).left ≠ (lower n s).right :=
  pair_left_ne_right n s.val

@[simp]
theorem top_trace (n : ℕ) : (top n).trace = 1 := by
  simp [top, topIndex, pair]

private theorem neg_sum_remove {I M : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup M] (f : I → M) (i : I) :
    -f i - ∑ j : {j : I // j ≠ i}, f j = -∑ j : I, f j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f i]
  abel

theorem signed_trace (n : ℕ) :
    (top n).trace - ∑ s : LowerIndex n, (lower n s).trace = (n + 2 : ℤ) ^ 2 - 1 := by
  simp only [top, lower, WedgePair.negTerm_trace]
  rw [neg_sum_remove (fun s => (pair n s).trace) (topIndex n), sum_trace]
  ring

theorem signed_contract (n : ℕ) (d : Fin 3 →₀ ℕ)
    (hd : d.sum (fun _ m => m) = n) (u : Fin 3) :
    (top n).contract u (MvPolynomial.monomial d 1) -
        ∑ s : LowerIndex n, (lower n s).contract u (MvPolynomial.monomial d 1) =
      (n + 2 : ℤ) •
        (if d 1 = 0 then MvPolynomial.X u * MvPolynomial.monomial d 1 else 0) := by
  simp only [top, lower, WedgePair.negTerm_contract]
  rw [neg_sum_remove (fun s => (pair n s).contract u (MvPolynomial.monomial d 1))
    (topIndex n), sum_contract_monomial n d hd u]
  split_ifs <;> simp
  ring

end

end DimTor.Lie.pTor.Seed.RankThree
