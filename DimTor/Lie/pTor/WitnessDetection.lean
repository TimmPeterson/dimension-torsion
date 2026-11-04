import DimTor.Lie.pTor.DetectorOld
import DimTor.Lie.pTor.WedgeNaturality
import DimTor.Lie.pTor.Witness
import DimTor.Lie.pTor.DetectionScalar

/-! # Evaluation of the detecting character on the explicit witness -/

namespace DimTor.Lie.pTor.Detector

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Seed.RankThree RootTable WordCharacters

theorem freeCharacter_old_lift (n : ℕ) (hp : (n + 2).Prime)
    (x y : Old n) (f : Fin n → Old n) :
    freeCharacter n (WedgeLift.lift hp (Sum.inl x) (Sum.inl y) (Sum.inl ∘ f)) =
      linear (R := ℤ) (oldValue n) (expansion (WedgeLift.lift hp x y f)) := by
  change linear (R := ℤ) (PrefixCharacters.oldWord (oldValue n))
      (expansion (WedgeLift.lift hp (Sum.inl x) (Sum.inl y) (Sum.inl ∘ f))) +
    linear (R := ℤ) (PrefixCharacters.markedWord
      (fun j xs => columnCharacter n xs (Finsupp.single j 1)))
      (expansion (WedgeLift.lift hp (Sum.inl x) (Sum.inl y) (Sum.inl ∘ f))) = _
  rw [← WedgeLift.lift_expansion_natural hp Sum.inl x y f,
    PrefixCharacters.linear_old_substitution, PrefixCharacters.linear_marked_substitution, add_zero]

theorem old_lift_value (n : ℕ) (hp : (n + 2).Prime)
    (x y : Old n) (f : Fin n → Old n) :
    linear (R := ℤ) (oldValue n) (expansion (WedgeLift.lift hp x y f)) =
      (n.factorial : ℤ) • rowCharacter n (blocks (Finset.univ.val.map (WedgeLift.inputs x y f)))
        (Seed.bracketRow x.2 y.2 (∏ i : Fin n, MvPolynomial.X (f i).2)) := by
  rw [old_linear_homogeneous n _ _ (WedgeLift.lift_support hp x y f)]
  have hc : (Finset.univ.val.map (WedgeLift.inputs x y f)).card = n + 2 := by
    simp only [Multiset.card_map]
    change Fintype.card (WedgeLift.Alphabet n) = n + 2
    simp [WedgeLift.Alphabet]
  rw [if_pos hc, WedgeLift.lift_collapsedRow, map_smul]
  simp only [Nat.add_sub_cancel_right]
  rfl

theorem blocks_wedge_inputs (n : ℕ) (l r : Witness.Block n)
    (x y : Fin 3) (f : Fin n → Fin 3) :
    blocks (Finset.univ.val.map
      (WedgeLift.inputs (l, x) (r, y) (fun i => ((none, f i) : Old n)))) =
      ((l.toList ++ r.toList : List (Fin (width n))) : Multiset (Fin (width n))) := by
  rw [WedgeLift.inputs_multiset]
  cases l <;> cases r <;> simp [blocks]

theorem term_value (n : ℕ) (hp : (n + 2).Prime) (b l r : Witness.Block n) :
    freeCharacter n (Witness.term n hp b l r) =
      (n.factorial : ℤ) • rowCharacter n
        (((l.toList ++ r.toList : List (Fin (width n))) : Multiset (Fin (width n))))
        (family n b).row := by
  rw [Witness.term, map_smul]
  change (family n b).coefficient •
      freeCharacter n (WedgeLift.lift hp
        (Sum.inl (l, (family n b).left)) (Sum.inl (r, (family n b).right))
        (Sum.inl ∘ (fun i => ((none, Witness.context n b i) : Old n)))) = _
  rw [freeCharacter_old_lift, old_lift_value]
  erw [blocks_wedge_inputs n l r (family n b).left (family n b).right (Witness.context n b)]
  rw [Witness.context_spec]
  rw [smul_comm, ← map_smul]
  rfl

theorem term_value_top (n : ℕ) (hp : (n + 2).Prime) :
    freeCharacter n (Witness.term n hp none none none) =
      (n.factorial : Value n) * ((family n none).trace : ℤ) := by
  rw [term_value, rowCharacter_apply]
  simp [oldProbe, Seed.WedgePair.trace, zsmul_eq_mul]

theorem term_value_lower (n : ℕ) (hp : (n + 2).Prime) (r : Fin (width n)) :
    freeCharacter n (Witness.term n hp (some r) (some r) (some r)) =
      (n.factorial : Value n) * ((n + 2 : Value n) ^ (2 * depth r) *
        ((family n (some r)).trace : ℤ)) := by
  rw [term_value, rowCharacter_apply]
  change (n.factorial : ℤ) • oldProbe (n + 2 : Value n)
    (fun b => ((family n b).probe (family n (some r)).row : ℤ)) (Multiset.replicate 2 r) = _
  rw [oldProbe, selector_pair]
  simp only [Seed.WedgePair.trace, zsmul_eq_mul, Int.cast_natCast]

theorem term_value_mixed_left (n : ℕ) (hp : (n + 2).Prime) (r : Fin (width n)) :
    freeCharacter n (Witness.term n hp (some r) (some r) none) =
      (n.factorial : Value n) * ((n + 2 : Value n) ^ depth r *
        ((family n (some r)).trace : ℤ)) := by
  rw [term_value, rowCharacter_apply]
  change (n.factorial : ℤ) • oldProbe (n + 2 : Value n)
    (fun b => ((family n b).probe (family n (some r)).row : ℤ)) {r} = _
  rw [oldProbe, selector_singleton]
  simp only [Seed.WedgePair.trace, zsmul_eq_mul, Int.cast_natCast]

theorem term_value_mixed_right (n : ℕ) (hp : (n + 2).Prime) (r : Fin (width n)) :
    freeCharacter n (Witness.term n hp (some r) none (some r)) =
      (n.factorial : Value n) * ((n + 2 : Value n) ^ depth r *
        ((family n (some r)).trace : ℤ)) := by
  rw [term_value, rowCharacter_apply]
  change (n.factorial : ℤ) • oldProbe (n + 2 : Value n)
    (fun b => ((family n b).probe (family n (some r)).row : ℤ)) {r} = _
  rw [oldProbe, selector_singleton]
  simp only [Seed.WedgePair.trace, zsmul_eq_mul, Int.cast_natCast]

end

end DimTor.Lie.pTor.Detector
