import DimTor.Lie.nTor.IntegralModel

/-! # The original bracket and its prescribed chain relations -/

namespace DimTor.Lie.nTor.IntegralModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters

abbrev Free (k : ℕ) := FreeLieAlgebra ℤ (Generators k)

def old {k : ℕ} (x : TupleRelation.Alphabet k) : Free k :=
  FreeLieAlgebra.of ℤ (some (Sum.inl x))

def auxiliary {k : ℕ} (a : Inputs k) : Free k :=
  FreeLieAlgebra.of ℤ (some (Sum.inr a))

def q (k : ℕ) : Free k := FreeLieAlgebra.of ℤ none

def tupleLift {k : ℕ} (a : Inputs k) : Free k :=
  Dynkin.map old old (endpoints k a)

def unscaled (k : ℕ) : Free k :=
  Dynkin.word (R := ℤ) (old ∘ Sum.inl) (old ∘ Sum.inl)
    (PermutationWords.word (1 : Equiv.Perm (Fin (k + 1)))).toList

@[simp] theorem evaluate_old {k : ℕ} (c : Inputs k → ℕ) (x : TupleRelation.Alphabet k) :
    evaluate c (old x) = LieAlgebra.SemiDirectSum.inl
      (DerivationExtension.action ((k + 1 : ℤ) • D k)) (generator (Sum.inl x)) := by
  simp [evaluate, old, seed, DifferentialWords.generators, ChainDerivation.start]

@[simp] theorem evaluate_auxiliary {k : ℕ} (c : Inputs k → ℕ) (a : Inputs k) :
    evaluate c (auxiliary a) = LieAlgebra.SemiDirectSum.inl
      (DerivationExtension.action ((k + 1 : ℤ) • D k)) (generator (Sum.inr (a, c a - 1))) := by
  simp [evaluate, auxiliary, seed, DifferentialWords.generators, ChainDerivation.start]

@[simp] theorem evaluate_q {k : ℕ} (c : Inputs k → ℕ) :
    evaluate c (q k) = DerivationExtension.q ((k + 1 : ℤ) • D k) := by
  simp [evaluate, q, seed, DifferentialWords.generators]

theorem evaluate_tupleLift {k : ℕ} (c : Inputs k → ℕ) (a : Inputs k) :
    evaluate c (tupleLift a) = LieAlgebra.SemiDirectSum.inl
      (DerivationExtension.action ((k + 1 : ℤ) • D k))
      (ChainDerivation.embed (endpoints k a)) := by
  apply TupleRelation.tuple_linear_eq
    ((evaluate c).toLinearMap.comp (Dynkin.map old old))
    ((LieAlgebra.SemiDirectSum.inl
      (DerivationExtension.action ((k + 1 : ℤ) • D k))).toLinearMap.comp
      ChainDerivation.embed.toLinearMap) _ a.1 a.2
  intro x
  simp [generator, Dynkin.map_single, Dynkin.word, Dynkin.wordAction_nil,
    evaluate_old, ChainDerivation.embed, Function.comp_def]

theorem evaluate_unscaled {k : ℕ} (c : Inputs k → ℕ) :
    evaluate c (unscaled k) = LieAlgebra.SemiDirectSum.inl
      (DerivationExtension.action ((k + 1 : ℤ) • D k))
      (ChainDerivation.embed
        (associativeEval TupleRelation.old (UniversalDynkin.omega (R := ℤ) (k + 1)))) := by
  let h : Algebra ℤ (Fin (k + 1)) →ₗ⁅ℤ⁆ Ambient k :=
    (LieAlgebra.SemiDirectSum.inl (DerivationExtension.action ((k + 1 : ℤ) • D k))).comp
      (ChainDerivation.embed.toLieHom.comp (associativeEval TupleRelation.old).toLieHom)
  have hf : evaluate c ∘ (old ∘ Sum.inl) = h ∘ generator := by
    funext i
    simp [h, generator, TupleRelation.old, ChainDerivation.embed, Function.comp_def]
  change evaluate c (unscaled k) = h (UniversalDynkin.omega (R := ℤ) (k + 1))
  rw [unscaled, Dynkin.word_natural, hf, ← Dynkin.word_natural]
  rfl

theorem character_unscaled {k : ℕ} (c : Inputs k → ℕ) : character c (unscaled k) = 1 := by
  change coefficient k (evaluate c (unscaled k)) = 1
  rw [evaluate_unscaled, coefficient_inl, ChainDerivation.projection_embed,
    TupleRelation.character_witness]

theorem map_right_ad_pow {L M : Type*} [LieRing L] [LieRing M]
    (h : L →ₗ⁅ℤ⁆ M) (x y : L) (r : ℕ) :
    h (((-LieAlgebra.ad ℤ L x) ^ r) y) =
      ((-LieAlgebra.ad ℤ M (h x)) ^ r) (h y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
    change h (-⁅x, ((-LieAlgebra.ad ℤ L x) ^ r) y⁆) = _
    rw [map_neg, LieHom.map_lie, ih]
    rfl

def shifted {k : ℕ} (c : Inputs k → ℕ) (a : Inputs k) : Free k :=
  ((-LieAlgebra.ad ℤ (Free k) (q k)) ^ c a) (auxiliary a)

theorem evaluate_shifted {k : ℕ} (c : Inputs k → ℕ) (hc : ∀ a, 0 < c a) (a : Inputs k) :
    evaluate c (shifted c a) = (k + 1 : ℤ) ^ c a • evaluate c (tupleLift a) := by
  rw [shifted, map_right_ad_pow, evaluate_q, evaluate_auxiliary,
    DerivationExtension.right_ad_pow, DerivationExtension.smul_pow_apply]
  have hchain := ChainDerivation.pow_chain (endpoints k) a (c a - 1)
  rw [Nat.sub_add_cancel (hc a)] at hchain
  change ((D k).toLinearMap ^ c a) (generator (Sum.inr (a, c a - 1))) =
    ChainDerivation.embed (endpoints k a) at hchain
  rw [hchain, map_smul, evaluate_tupleLift]

theorem associative_tuple {A : Type*} [Ring A] {k : ℕ}
    (h : Free k →ₗ⁅ℤ⁆ A) (a : Inputs k) :
    associativeEval (h ∘ old) (endpoints k a) = h (tupleLift a) := by
  apply TupleRelation.tuple_linear_eq (associativeEval (h ∘ old)).toLinearMap
    (h.toLinearMap.comp (Dynkin.map old old)) _ a.1 a.2
  intro x
  simp [generator, Dynkin.map_single, Dynkin.word, Dynkin.wordAction_nil,
    Function.comp_def]

theorem associative_unscaled {A : Type*} [Ring A] {k : ℕ}
    (h : Free k →ₗ⁅ℤ⁆ A) :
    associativeEval (h ∘ old)
      (associativeEval (TupleRelation.old (R := ℤ)) (UniversalDynkin.omega (R := ℤ) (k + 1))) =
      h (unscaled k) := by
  change associativeEval (h ∘ old)
    (associativeEval (fun i : Fin (k + 1) =>
      MonoidAlgebra.single (FreeMonoid.of (Sum.inl i : TupleRelation.Alphabet k)) (1 : ℤ))
      (UniversalDynkin.omega (R := ℤ) (k + 1))) = _
  rw [associativeEval_substitute_generators (h ∘ old) Sum.inl]
  change (associativeEval ((h ∘ old) ∘ Sum.inl)).toLieHom
    (Dynkin.word (R := ℤ) generator generator
      (PermutationWords.word (1 : Equiv.Perm (Fin (k + 1)))).toList) = _
  rw [Dynkin.word_natural, unscaled, Dynkin.word_natural]
  have hf : (associativeEval (R := ℤ) ((h ∘ old) ∘ Sum.inl)).toLieHom ∘ generator =
      h ∘ (old ∘ Sum.inl) := by
    funext i
    simp [generator, Function.comp_def]
  rw [hf]

end

end DimTor.Lie.nTor.IntegralModel
