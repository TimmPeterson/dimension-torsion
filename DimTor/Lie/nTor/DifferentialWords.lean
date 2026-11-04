import DimTor.Lie.nTor.DerivationExtension
import DimTor.Lie.nTor.WeightedWords

/-! # Moving derivations onto the inputs of Lie words -/

namespace DimTor.Lie.nTor.DifferentialWords

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor

universe u v w

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {X : Type w}

def input (D : LieDerivation R L L) (f : X → L) (a : X × ℕ) : L :=
  (D.toLinearMap ^ a.2) (f a.1)

/-- Lie words with a fixed number of inputs and a fixed total number of derivatives. -/
def words (D : LieDerivation R L L) (f : X → L) (k l : ℕ) : Submodule R L :=
  WeightedWords.span (input D f) Prod.snd k l

theorem eval_mem (D : LieDerivation R L L) (f : X → L) (t : FreeMagma (X × ℕ)) :
    Dynkin.eval (input D f) t ∈ words D f t.length (Dynkin.weight Prod.snd t) :=
  Submodule.subset_span ⟨t, ⟨rfl, rfl⟩, rfl⟩

theorem input_mem (D : LieDerivation R L L) (f : X → L) (x : X) (r : ℕ) :
    (D.toLinearMap ^ r) (f x) ∈ words D f 1 r :=
  eval_mem D f (FreeMagma.of (x, r))

theorem lie_mem (D : LieDerivation R L L) (f : X → L) {k l k' l' : ℕ} {x y : L}
    (hx : x ∈ words D f k l) (hy : y ∈ words D f k' l') :
    ⁅x, y⁆ ∈ words D f (k + k') (l + l') :=
  WeightedWords.lie_mem (input D f) Prod.snd hx hy

theorem derivation_eval_mem (D : LieDerivation R L L) (f : X → L)
    (t : FreeMagma (X × ℕ)) :
    D (Dynkin.eval (input D f) t) ∈
      words D f t.length (Dynkin.weight Prod.snd t + 1) := by
  induction t using FreeMagma.rec with
  | of a =>
    have h := input_mem D f a.1 (a.2 + 1)
    simpa only [pow_succ', Module.End.mul_apply] using h
  | mul s t hs ht =>
    rw [Dynkin.eval, LieDerivation.apply_lie_eq_add]
    apply Submodule.add_mem
    · simpa only [FreeMagma.length, Dynkin.weight, Nat.add_assoc] using
        lie_mem D f (eval_mem D f s) ht
    · simpa only [FreeMagma.length, Dynkin.weight, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using lie_mem D f hs (eval_mem D f t)

/-- The Leibniz rule increases the total derivative count by one. -/
theorem derivation_mem (D : LieDerivation R L L) (f : X → L) {k l : ℕ} {x : L}
    (hx : x ∈ words D f k l) : D x ∈ words D f k (l + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ⟨rfl, rfl⟩, rfl⟩ := hx
    exact derivation_eval_mem D f t
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

def inputCount (t : FreeMagma (Option X)) : ℕ :=
  Dynkin.weight (fun b => b.elim 0 (fun _ => 1)) t

def derivativeCount (t : FreeMagma (Option X)) : ℕ :=
  Dynkin.weight (fun b => b.elim 1 (fun _ => 0)) t

theorem counts_add (t : FreeMagma (Option X)) :
    inputCount t + derivativeCount t = t.length := by
  induction t using FreeMagma.rec with
  | of a => cases a <;> rfl
  | mul s t hs ht =>
    change (inputCount s + inputCount t) + (derivativeCount s + derivativeCount t) = _
    change _ = s.length + t.length
    omega

def generators (D : LieDerivation R L L) (f : X → L) :
    Option X → DerivationExtension.Extension D :=
  fun b => b.elim (DerivationExtension.q D)
    (LieAlgebra.SemiDirectSum.inl (DerivationExtension.action D) ∘ f)

/-- Each occurrence of the adjoined derivation contributes one scalar factor.
The remaining term is a linear combination of Lie words in differentiated inputs. -/
theorem eval_scaled (D : LieDerivation R L L) (f : X → L) (a : R)
    (t : FreeMagma (Option X)) :
    t = FreeMagma.of none ∨
      ∃ z ∈ words D f (inputCount t) (derivativeCount t),
        Dynkin.eval (generators (a • D) f) t =
          LieAlgebra.SemiDirectSum.inl (DerivationExtension.action (a • D))
            (a ^ derivativeCount t • z) := by
  induction t using FreeMagma.rec with
  | of b =>
    cases b with
    | none => exact Or.inl rfl
    | some x =>
      right
      refine ⟨f x, ?_, ?_⟩
      · exact input_mem D f x 0
      · simp [generators, Dynkin.eval, derivativeCount, Dynkin.weight]
  | mul s t hs ht =>
    right
    rcases hs with rfl | ⟨x, hx, hs⟩ <;> rcases ht with rfl | ⟨y, hy, ht⟩
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      simp [Dynkin.eval, generators]
    · refine ⟨-D y, ?_, ?_⟩
      · simpa only [inputCount, derivativeCount, Dynkin.weight, Option.elim_none,
          Nat.zero_add, Nat.add_comm 1] using
          (words D f (inputCount t) (derivativeCount t + 1)).neg_mem (derivation_mem D f hy)
      · change ⁅DerivationExtension.q (a • D), Dynkin.eval (generators (a • D) f) t⁆ = _
        rw [ht, ← lie_skew, DerivationExtension.lie_inl_q]
        simp only [derivativeCount, Dynkin.weight, Option.elim_none,
          LieDerivation.smul_apply, map_smul, map_neg, smul_neg, smul_smul, pow_add,
          pow_one, mul_comm]
    · refine ⟨D x, ?_, ?_⟩
      · simpa only [inputCount, derivativeCount, Dynkin.weight, Option.elim_none,
          Nat.add_zero] using derivation_mem D f hx
      · change ⁅Dynkin.eval (generators (a • D) f) s, DerivationExtension.q (a • D)⁆ = _
        rw [hs, DerivationExtension.lie_inl_q]
        simp only [derivativeCount, Dynkin.weight, Option.elim_none,
          LieDerivation.smul_apply, map_smul, smul_smul, pow_add, pow_one]
    · refine ⟨⁅x, y⁆, lie_mem D f hx hy, ?_⟩
      change ⁅Dynkin.eval (generators (a • D) f) s,
        Dynkin.eval (generators (a • D) f) t⁆ = _
      rw [hs, ht, ← LieHom.map_lie]
      simp only [smul_lie, lie_smul, smul_smul, derivativeCount, Dynkin.weight, pow_add,
        mul_comm]

end

end DimTor.Lie.nTor.DifferentialWords
