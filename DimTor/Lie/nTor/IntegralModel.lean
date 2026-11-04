import DimTor.Lie.nTor.WeightedCharacter
import DimTor.Lie.nTor.WordFiltration

/-! # The integral derivation model and its lower central character -/

namespace DimTor.Lie.nTor.IntegralModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters
open scoped BigOperators

abbrev Inputs (k : ℕ) := TupleRelation.Index k × Fin (k + 1)
abbrev Letters (k : ℕ) := ChainDerivation.Alphabet (TupleRelation.Alphabet k) (Inputs k)
abbrev Base (k : ℕ) := Algebra ℤ (Letters k)
abbrev Generators (k : ℕ) := Option (TupleRelation.Alphabet k ⊕ Inputs k)

def endpoints (k : ℕ) : Inputs k → Algebra ℤ (TupleRelation.Alphabet k) :=
  fun a => TupleRelation.tuple a.1 a.2

def D (k : ℕ) : LieDerivation ℤ (Base k) (Base k) := ChainDerivation.derivation (endpoints k)

abbrev Ambient (k : ℕ) := DerivationExtension.Extension ((k + 1 : ℤ) • D k)

def seed {k : ℕ} (c : Inputs k → ℕ) : Generators k → Ambient k :=
  DifferentialWords.generators ((k + 1 : ℤ) • D k) (ChainDerivation.start c)

def evaluate {k : ℕ} (c : Inputs k → ℕ) : FreeLieAlgebra ℤ (Generators k) →ₗ⁅ℤ⁆ Ambient k :=
  FreeLieAlgebra.lift ℤ (seed c)

def coefficient (k : ℕ) : Ambient k →ₗ[ℤ] ℤ :=
  TupleRelation.character.comp (ChainDerivation.projection.toLinearMap.comp
    (LieAlgebra.SemiDirectSum.projl (DerivationExtension.action ((k + 1 : ℤ) • D k))))

def character {k : ℕ} (c : Inputs k → ℕ) : FreeLieAlgebra ℤ (Generators k) →ₗ[ℤ] ℤ :=
  (coefficient k).comp (evaluate c).toLinearMap

@[simp] theorem coefficient_inl (k : ℕ) (P : Base k) :
    coefficient k (LieAlgebra.SemiDirectSum.inl
      (DerivationExtension.action ((k + 1 : ℤ) • D k)) P) =
      TupleRelation.character (ChainDerivation.projection P) := rfl

@[simp] theorem coefficient_q (k : ℕ) :
    coefficient k (DerivationExtension.q ((k + 1 : ℤ) • D k)) = 0 := by
  change TupleRelation.character (ChainDerivation.projection (0 : Base k)) = 0
  simp

/-- Every sufficiently long generator word has character divisible by `n^(M+1)`. -/
theorem long_word_dvd {k : ℕ} (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hc : ∀ a j, 0 < c a j)
    (hsep : ∀ ν : TupleRelation.Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0)
    (t : FreeMagma (Generators k)) (hlen : k + 1 + M ≤ t.length) :
    (k + 1 : ℤ) ^ (M + 1) ∣ coefficient k (Dynkin.eval (seed (fun a => c a.1 a.2)) t) := by
  obtain ht | ⟨z, hz, he⟩ := DifferentialWords.eval_scaled
    (D k) (ChainDerivation.start (fun a : Inputs k => c a.1 a.2)) (k + 1 : ℤ) t
  · subst t
    change (k + 1 : ℤ) ^ (M + 1) ∣
      coefficient k (DerivationExtension.q ((k + 1 : ℤ) • D k))
    rw [coefficient_q]
    exact dvd_zero _
  change Dynkin.eval (seed (fun a => c a.1 a.2)) t = _ at he
  rw [he, coefficient_inl, map_smul, map_smul]
  change (k + 1 : ℤ) ^ (M + 1) ∣
    (k + 1 : ℤ) ^ DifferentialWords.derivativeCount t *
      TupleRelation.character (ChainDerivation.projection z)
  have hp := ChainDerivation.projection_words (endpoints k)
    (fun a : Inputs k => c a.1 a.2) (fun a => hc a.1 a.2) hz
  have hcounts := DifferentialWords.counts_add t
  by_cases hlarge : k + 1 < DifferentialWords.inputCount t
  · have hzlen := ChainDerivation.weighted_words_length (endpoints k)
      (fun a : Inputs k => c a.1 a.2)
      (fun a => TupleRelation.tuple_mem_length_one a.1 a.2) hp
    rw [TupleRelation.character_zero_of_length hzlen hlarge, mul_zero]
    exact dvd_zero _
  · have hl : M ≤ DifferentialWords.derivativeCount t := by omega
    by_cases hmore : M < DifferentialWords.derivativeCount t
    · exact (pow_dvd_pow (k + 1 : ℤ) (Nat.succ_le_of_lt hmore)).trans (dvd_mul_right _ _)
    · have hl' : DifferentialWords.derivativeCount t = M := by omega
      have hk' : DifferentialWords.inputCount t = k + 1 := by omega
      rw [hk', hl'] at hp
      obtain ⟨r, hr⟩ := TupleRelation.character_weighted_span_dvd c M hsep hp
      rw [hl', hr, pow_succ]
      exact ⟨r, by simp only [Nat.cast_add, Nat.cast_one, mul_assoc]⟩

/-- The divisibility bound holds on the whole lower central term. -/
theorem lowerCentralSeries_dvd {k : ℕ}
    (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hc : ∀ a j, 0 < c a j)
    (hsep : ∀ ν : TupleRelation.Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0)
    {z : FreeLieAlgebra ℤ (Generators k)}
    (hz : z ∈ LieModule.lowerCentralSeries ℤ (FreeLieAlgebra ℤ (Generators k))
      (FreeLieAlgebra ℤ (Generators k)) (k + 1 + M - 1)) :
    (k + 1 : ℤ) ^ (M + 1) ∣ character (fun a => c a.1 a.2) z := by
  have hle : WordFiltration.degreeAtLeast (R := ℤ) (X := Generators k)
      (k + 1 + M - 1 + 1) ≤
      Submodule.comap (character (fun a => c a.1 a.2))
        (Ideal.span {(k + 1 : ℤ) ^ (M + 1)}) := by
    rw [WordFiltration.degreeAtLeast, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    change k + 1 + M - 1 + 1 ≤ t.length at ht
    apply Ideal.mem_span_singleton.mpr
    change (k + 1 : ℤ) ^ (M + 1) ∣ coefficient k
      (evaluate (fun a => c a.1 a.2) (Dynkin.eval (FreeLieAlgebra.of ℤ) t))
    rw [evaluate, Dynkin.lift_eval]
    exact long_word_dvd c M hc hsep t (by omega)
  exact Ideal.mem_span_singleton.mp (hle (WordFiltration.lowerCentralSeries_le _ hz))

end

end DimTor.Lie.nTor.IntegralModel
