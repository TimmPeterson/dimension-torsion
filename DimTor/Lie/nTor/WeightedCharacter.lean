import DimTor.Lie.nTor.TupleCharacter
import DimTor.Lie.nTor.ChainWeights
import DimTor.Lie.nTor.MultisetTupleCosts
import DimTor.Lie.nTor.TreeInputs

/-! # The character on Lie words of the distinguished total cost -/

namespace DimTor.Lie.nTor.TupleRelation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters
open scoped BigOperators

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Separating costs force a short word of total cost `M` to use one whole tuple. -/
theorem character_weighted_tree_dvd (c : Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hsep : ∀ ν : Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0)
    (t : FreeMagma (Alphabet k ⊕ (Index k × Fin (k + 1))))
    (hlen : t.length ≤ k + 1)
    (hweight : Dynkin.weight (ChainDerivation.weight (fun a => c a.1 a.2)) t = M) :
    ((k + 1 : ℕ) : R) ∣
      character (Dynkin.eval (ChainDerivation.endpoint (fun a => tuple (R := R) a.1 a.2)) t) := by
  classical
  obtain ⟨a, ha⟩ := multiset_eq_tuple c M (by simpa only [Fintype.card_fin] using hsep)
    (TreeInputs.inputs t)
    (by simpa only [TreeInputs.card_inputs, Fintype.card_fin] using hlen)
    ((TreeInputs.sum_weight _ t).trans hweight)
  let slot : Alphabet k ⊕ (Index k × Fin (k + 1)) → Fin (k + 1) :=
    Sum.elim (fun _ => 0) Prod.snd
  let s := FreeMagma.map slot t
  have hs : TreeInputs.inputs s = Finset.univ.val := by
    rw [TreeInputs.inputs_map, ha, Multiset.map_map]
    exact Multiset.map_id _
  have he : Dynkin.eval (ChainDerivation.endpoint (fun b => tuple (R := R) b.1 b.2)) t =
      Dynkin.eval (tuple (R := R) a) s := by
    rw [Dynkin.eval_map (R := R)]
    apply TreeInputs.eval_congr
    intro x hx
    rw [ha, Multiset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    rfl
  rw [he, character_tuple a s hs]
  split_ifs
  · rw [← Nat.cast_smul_eq_nsmul R, smul_eq_mul]
    exact dvd_mul_right _ _
  · exact dvd_zero _

/-- The same vanishing holds on the entire span of words with the prescribed indices. -/
theorem character_weighted_span_dvd (c : Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hsep : ∀ ν : Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0)
    {z : Algebra R (Alphabet k)}
    (hz : z ∈ WeightedWords.span (R := R)
      (ChainDerivation.endpoint (fun a : Index k × Fin (k + 1) => tuple (R := R) a.1 a.2))
      (ChainDerivation.weight (fun a : Index k × Fin (k + 1) => c a.1 a.2)) (k + 1) M) :
    ((k + 1 : ℕ) : R) ∣ character z := by
  have hle : WeightedWords.span (R := R)
      (ChainDerivation.endpoint (fun a : Index k × Fin (k + 1) => tuple (R := R) a.1 a.2))
      (ChainDerivation.weight (fun a : Index k × Fin (k + 1) => c a.1 a.2)) (k + 1) M ≤
      Submodule.comap character (Ideal.span {((k + 1 : ℕ) : R)}) := by
    rw [WeightedWords.span, Submodule.span_le]
    rintro _ ⟨t, ⟨hlen, hweight⟩, rfl⟩
    exact Ideal.mem_span_singleton.mpr (character_weighted_tree_dvd c M hsep t hlen.le hweight)
  exact Ideal.mem_span_singleton.mp (hle hz)

end

end DimTor.Lie.nTor.TupleRelation
