import DimTor.Grp.pTor.TopDegree
import DimTor.Lie.pTor.WitnessDimension
import DimTor.Lie.pTor.WitnessNonzero

/-! # The Lie-tensor seed on the underlying additive group

The group theorem does not require a finitely generated example. Using every element
of the existing Lie example as a letter avoids choosing a cyclic presentation of its
additive group. Additivity will be imposed by the relation chains.
-/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor
open scoped BigOperators

abbrev Input (n : ℕ) := Witness.Example n

def generatorValue (n : ℕ) (i : Witness.Letter n) : Input n :=
  CompressedPresentation.quotientMap (n + 2) (Seed.RankThree.family n) (FreeLieAlgebra.of ℤ i)

def polynomial (n : ℕ) (hp : (n + 2).Prime) : FreeLieAlgebra ℤ (Input n) :=
  FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℤ ∘ generatorValue n) (Witness.freeWitness n hp)

def evaluation (n : ℕ) : FreeLieAlgebra ℤ (Input n) →ₗ⁅ℤ⁆ Input n :=
  FreeLieAlgebra.lift ℤ id

theorem polynomial_degree (n : ℕ) (hp : (n + 2).Prime) :
    polynomial n hp ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma (Input n) | t.length = n + 2}) :=
  Dynkin.rename_mem_homogeneous_span (generatorValue n) (n + 2) (Witness.freeWitness_degree n hp)

theorem evaluation_polynomial (n : ℕ) (hp : (n + 2).Prime) :
    evaluation n (polynomial n hp) = Witness.element n hp := by
  have he : (evaluation n).comp (FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℤ ∘ generatorValue n)) =
      CompressedPresentation.quotientMap (n + 2) (Seed.RankThree.family n) := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [evaluation, generatorValue]
  exact DFunLike.congr_fun he (Witness.freeWitness n hp)

/-- This identity is in the tensor algebra of the additive group, before any group realization. -/
theorem tensor_polynomial (n : ℕ) (hp : (n + 2).Prime) :
    FreeLieAlgebra.lift ℤ (TensorAlgebra.ι ℤ) (polynomial n hp) =
      ∑ r : Fin (Seed.RankThree.width n), Witness.twoMarked n r := by
  have he : (FreeLieAlgebra.lift ℤ (TensorAlgebra.ι ℤ)).comp
      (FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℤ ∘ generatorValue n)) =
        Witness.tensorEvaluation n := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [Witness.tensorEvaluation, generatorValue]
  exact (DFunLike.congr_fun he (Witness.freeWitness n hp)).trans (Witness.tensor_identity n hp)

theorem character_evaluation_ne_zero (n : ℕ) (hp : (n + 2).Prime) :
    Detector.character n (evaluation n (polynomial n hp)) ≠ 0 := by
  rw [evaluation_polynomial, Detector.element_value]
  have h := prime_detection_scalar_ne_zero hp (4 * Seed.RankThree.width n + 1)
  simpa only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat,
    show 4 * Seed.RankThree.width n + 1 + 1 = 4 * Seed.RankThree.width n + 2 by omega] using h

theorem exists_group_lift (n : ℕ) (hp : (n + 2).Prime) :
    ∃ g : MagnusModel.Group ℤ (Input n) (n + 2),
      g ∈ lowerCentralSeries (MagnusModel.Group ℤ (Input n) (n + 2)) (n + 1) ∧
        MagnusModel.valueMap ℤ (Input n) (n + 2) g = 1 +
          TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (WordCharacters.expansion (polynomial n hp)) := by
  simpa only [show n + 2 - 1 = n + 1 by omega] using
    TopDegree.exists_lift (Input n) (n + 2) (by omega) (polynomial_degree n hp)

end

end DimTor.Grp.pTor.SeedPolynomial
