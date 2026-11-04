import DimTor.Grp.pTor.SeedDimension
import DimTor.Grp.pTor.SeedCharacterLift
import DimTor.Grp.pTor.PresentationRetraction
import DimTor.Grp.pTor.HomogeneousInputs

/-! # Weights and linear terms of the concrete transfer inputs -/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters
open Presentation TriangularAction

abbrev WeightedInput (n : ℕ) :=
  WeightedLetter (Input n) ((marked n) ⊕ Input n) (Input n × Input n)

def inputCost (n : ℕ) : WeightedInput n → ℕ
  | .inl (.inl (.inl (.inl _))) => 0
  | .inl (.inl (.inl (.inr (.inl _)))) => 2
  | .inl (.inl (.inl (.inr (.inr _)))) => 3
  | .inl _ => 4
  | .inr (.inl (.inl _)) => 2
  | .inr (.inl (.inr _)) => 3
  | .inr (.inr _) => 4

def linearInput (n : ℕ) : WeightedInput n → FreeLieAlgebra ℤ (Input n)
  | .inl (.inl (.inl (.inl a))) => FreeLieAlgebra.of ℤ a
  | .inr (.inl (.inl b)) => (scaleUnit n : ℤ) ^ 2 • FreeLieAlgebra.of ℤ b.val
  | .inr (.inr ab) => (scaleUnit n : ℤ) ^ 4 •
      (FreeLieAlgebra.of ℤ (ab.1 + ab.2) - FreeLieAlgebra.of ℤ ab.1 - FreeLieAlgebra.of ℤ ab.2)
  | _ => 0

theorem inputCost_bound (n : ℕ) (i : WeightedInput n) :
    2 * inputWeight i ≤ 2 + inputCost n i := by
  rcases i with (((a | (b | a)) | ab) | ab) | ((b | a) | ab) <;>
    simp only [inputWeight, inputCost] <;> omega

theorem inputWeight_le_three (n : ℕ) (i : WeightedInput n) : inputWeight i ≤ 3 := by
  rcases i with (((a | (b | a)) | ab) | ab) | ((b | a) | ab) <;>
    simp only [inputWeight] <;> omega

theorem linearInput_degree (n : ℕ) (i : WeightedInput n) :
    linearInput n i ∈ homogeneousSpan (FreeLieAlgebra.of ℤ) 1 := by
  rcases i with (((a | (b | a)) | ab) | ab) | ((b | a) | ab)
  · exact homogeneousSpan_generator _ _
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (homogeneousSpan_generator _ _)
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (homogeneousSpan_generator _ _) (homogeneousSpan_generator _ _))
      (homogeneousSpan_generator _ _))

theorem linearInput_evaluation_mem (n : ℕ) (i : WeightedInput n) :
    evaluation n (linearInput n i) ∈
      LieModule.lowerCentralSeries ℤ (Input n) (Input n) (inputWeight i - 1) := by
  rcases i with (((a | (b | a)) | ab) | ab) | ((b | a) | ab)
  · trivial
  · simp only [linearInput, map_zero]; exact LieSubmodule.zero_mem _
  · simp only [linearInput, map_zero]; exact LieSubmodule.zero_mem _
  · simp only [linearInput, map_zero]; exact LieSubmodule.zero_mem _
  · simp only [linearInput, map_zero]; exact LieSubmodule.zero_mem _
  · change evaluation n ((scaleUnit n : ℤ) ^ 2 • FreeLieAlgebra.of ℤ b.val) ∈
      LieModule.lowerCentralSeries ℤ (Input n) (Input n) 1
    simp only [map_smul, evaluation, FreeLieAlgebra.lift_of_apply, id_eq]
    exact (LieModule.lowerCentralSeries ℤ (Input n) (Input n) 1).smul_mem _ b.property
  · simp only [linearInput, map_zero]; exact LieSubmodule.zero_mem _
  · simp only [linearInput, map_smul, map_sub, evaluation, FreeLieAlgebra.lift_of_apply,
      id_eq, add_sub_cancel_left, sub_self, smul_zero]
    exact LieSubmodule.zero_mem _

def ringInput (n : ℕ) (i : WeightedInput n) : TruncatedAlgebra.Ring ℤ (Input n) (n + 2) :=
  TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (expansion (linearInput n i))

theorem ringInput_positive (n : ℕ) (i : WeightedInput n) :
    ringInput n i ∈ TruncatedAlgebra.positiveIdeal ℤ (Input n) (n + 2) :=
  Ideal.mem_map_of_mem _ (TopDegree.expansion_mem_degreeIdeal _ 1 (linearInput_degree n i))

theorem ringInput_word_character_dvd {X : Type*} (n : ℕ) (σ : X → WeightedInput n)
    (t : FreeMagma X) (ht : t.length = n + 2)
    (hw : n + 4 ≤ Dynkin.weight (inputWeight ∘ σ) t) :
    (modulus n : ℤ) ∣ integerQuotientCharacter n (Dynkin.eval (ringInput n ∘ σ) t) := by
  let ℓ := linearInput n ∘ σ
  have hz : Dynkin.eval ℓ t ∈ homogeneousSpan (FreeLieAlgebra.of ℤ) (n + 2) :=
    ht ▸ homogeneousSpan_eval _ ℓ (fun i => linearInput_degree n (σ i)) t
  have hval := Dynkin.eval_mem_lowerCentralSeries (R := ℤ) (evaluation n ∘ ℓ)
    (fun i => inputWeight (σ i) - 1) (fun i => linearInput_evaluation_mem n (σ i)) t
  have hweights : (fun i => inputWeight (σ i) - 1 + 1) = inputWeight ∘ σ := by
    funext i
    exact Nat.sub_add_cancel (inputWeight_pos (σ i))
  rw [hweights] at hval
  have hzero : evaluation n (Dynkin.eval ℓ t) = 0 := by
    rw [Dynkin.eval_natural]
    have h := LieModule.antitone_lowerCentralSeries ℤ (Input n) (Input n)
      (show n + 3 ≤ Dynkin.weight (inputWeight ∘ σ) t - 1 by omega) hval
    rw [Witness.lowerCentralSeries_eq_bot] at h
    exact h
  have he : Dynkin.eval (ringInput n ∘ σ) t =
      TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (expansion (Dynkin.eval ℓ t)) := by
    clear ht hw hz hval hzero hweights
    induction t using FreeMagma.rec with
    | of i => rfl
    | mul s t hs ht =>
      simp only [Dynkin.eval, LieHom.map_lie]
      rw [hs, ht]
      simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]
  rw [he]
  change (modulus n : ℤ) ∣ TruncatedAlgebra.degreeCharacter (n + 2) (integerCharacter n)
    (TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (expansion (Dynkin.eval ℓ t)))
  rw [TruncatedAlgebra.degreeCharacter_expansion _ _ hz]
  exact integerCharacter_dvd_of_evaluation_eq_zero n hzero

end

end DimTor.Grp.pTor.SeedPolynomial
