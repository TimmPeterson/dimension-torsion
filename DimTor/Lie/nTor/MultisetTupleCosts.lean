import DimTor.Lie.nTor.FiniteTupleCosts
import Mathlib.Data.Multiset.Filter

/-! # Recognizing a complete tuple among a bounded multiset of inputs -/

namespace DimTor.Lie.nTor

open scoped BigOperators

variable {X I J : Type*} [Fintype I] [Fintype J]

theorem sum_input_counts_le [DecidableEq X] [DecidableEq I] [DecidableEq J]
    (s : Multiset (X ⊕ (I × J))) :
    (∑ a : I, ∑ j : J, s.count (Sum.inr (a, j))) ≤ s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | inl x =>
      simpa only [Multiset.count_cons, Sum.inr_ne_inl, if_false, zero_add,
        Multiset.card_cons] using ih.trans (Nat.le_succ _)
    | inr x =>
      obtain ⟨a, j⟩ := x
      simpa [Multiset.count_cons, Finset.sum_add_distrib, ite_and] using Nat.add_le_add_left ih 1

theorem sum_input_costs [DecidableEq X] [DecidableEq I] [DecidableEq J]
    (c : I → J → ℕ) (s : Multiset (X ⊕ (I × J))) :
    (∑ a : I, ∑ j : J, s.count (Sum.inr (a, j)) * c a j) =
      (s.map (Sum.elim (fun _ => 0) (fun x => c x.1 x.2))).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | inl x => simpa [Multiset.count_cons] using ih
    | inr x =>
      obtain ⟨a, j⟩ := x
      simpa [Multiset.count_cons, Finset.sum_add_distrib, add_mul, ite_mul, ite_and, add_comm] using
        congrArg (c a j + ·) ih

theorem multiset_eq_tuple [DecidableEq I] (c : I → J → ℕ) (M : ℕ)
    (hsep : ∀ ν : I → J → ℕ,
      (∑ a, ∑ j, ν a j) ≤ Fintype.card J →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0)
    (s : Multiset (X ⊕ (I × J))) (hlen : s.card ≤ Fintype.card J)
    (hweight : (s.map (Sum.elim (fun _ => 0) (fun x => c x.1 x.2))).sum = M) :
    ∃ a : I, s = Finset.univ.val.map (fun j : J => (Sum.inr (a, j) : X ⊕ (I × J))) := by
  classical
  obtain ⟨a, ha⟩ := hsep (fun a j => s.count (Sum.inr (a, j)))
    ((sum_input_counts_le s).trans hlen) ((sum_input_costs c s).trans hweight)
  refine ⟨a, Eq.symm (Multiset.eq_of_le_of_card_le ?_ ?_)⟩
  · apply Multiset.le_iff_count.mpr
    intro x
    rcases x with x | ⟨b, j⟩
    · simp
    · rw [ha b j]
      by_cases hba : b = a
      · subst b
        have hinj : Function.Injective (fun j : J => (Sum.inr (a, j) : X ⊕ (I × J))) := by
          intro j l h
          exact (Prod.mk.inj (Sum.inr.inj h)).2
        rw [Multiset.count_map_eq_count' _ _ hinj]
        simp
      · simp [hba, Ne.symm hba]
  · simpa only [Multiset.card_map, Finset.card_univ] using hlen

end DimTor.Lie.nTor
