import DimTor.Lie.nTor.SeparatingWeights

/-! # Separating costs for arbitrary finite sets of slots -/

namespace DimTor.Lie.nTor

open scoped BigOperators

theorem exists_finite_tuple_costs (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [Nonempty J] :
    ∃ (c : I → J → ℕ) (M : ℕ),
      0 < M ∧ (∀ a j, 0 < c a j) ∧ (∀ a, (∑ j, c a j) = M) ∧
      ∀ ν : I → J → ℕ,
        (∑ a, ∑ j, ν a j) ≤ Fintype.card J →
        (∑ a, ∑ j, ν a j * c a j) = M →
        ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0 := by
  classical
  let k := Fintype.card J - 1
  have hk : k + 1 = Fintype.card J := Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)
  let e : J ≃ Option (Fin k) := Fintype.equivOfCardEq (by simp [hk])
  obtain ⟨c, M, hM, hc, hsum, hsep⟩ := exists_separating_tuple_costs I k
  refine ⟨fun a j => c a (e j), M, hM, fun a j => hc a (e j), ?_, ?_⟩
  · intro a
    exact (Equiv.sum_comp e (c a)).trans (hsum a)
  · intro ν hcount htotal
    have hcount' : (∑ a, ∑ j, ν a (e.symm j)) ≤ k + 1 := by
      simpa only [Equiv.sum_comp, hk] using hcount
    have htotal' : (∑ a, ∑ j, ν a (e.symm j) * c a j) = M := by
      convert htotal using 1
      apply Finset.sum_congr rfl
      intro a _
      simpa only [Equiv.apply_symm_apply] using
        Equiv.sum_comp e.symm (fun j => ν a j * c a (e j))
    obtain ⟨a₀, ha₀⟩ := hsep (fun a j => ν a (e.symm j)) hcount' htotal'
    exact ⟨a₀, fun a j => by simpa only [Equiv.symm_apply_apply] using ha₀ a (e j)⟩

end DimTor.Lie.nTor
