import DimTor.Grp.pTor.SeedPolynomial
import DimTor.Grp.pTor.DegreeCharacter

/-! # An associative character detecting the seed

Lifting each additive-group element to the existing free Lie presentation extends
its detecting character to associative words. On Lie polynomials the extension is
independent of the chosen representatives.
-/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters

def representative (n : ℕ) (a : Input n) : CompressedPresentation.Free (Fin 3) (Seed.RankThree.width n) :=
  Classical.choose (CompressedPresentation.quotientMap_surjective (n + 2) (Seed.RankThree.family n) a)

@[simp]
theorem representative_spec (n : ℕ) (a : Input n) :
    CompressedPresentation.quotientMap (n + 2) (Seed.RankThree.family n) (representative n a) = a :=
  Classical.choose_spec (CompressedPresentation.quotientMap_surjective (n + 2) (Seed.RankThree.family n) a)

def rawCharacter (n : ℕ) : Algebra ℤ (Witness.Letter n) →ₗ[ℤ] Detector.Value n :=
  linear (PrefixCharacters.oldWord (Detector.oldValue n)) +
    linear (PrefixCharacters.markedWord (fun j xs => Detector.columnCharacter n xs (Finsupp.single j 1)))

@[simp]
theorem rawCharacter_expansion (n : ℕ) (z : FreeLieAlgebra ℤ (Witness.Letter n)) :
    rawCharacter n (expansion z) = Detector.freeCharacter n z := rfl

def tensorCharacter (n : ℕ) : Algebra ℤ (Input n) →ₗ[ℤ] Detector.Value n :=
  (rawCharacter n).comp (associativeEval (fun a => expansion (representative n a))).toLinearMap

theorem tensorCharacter_expansion (n : ℕ) (z : FreeLieAlgebra ℤ (Input n)) :
    tensorCharacter n (expansion z) = Detector.character n (evaluation n z) := by
  have hsub : FreeLieAlgebra.lift ℤ (fun a => expansion (representative n a)) =
      expansion.comp (FreeLieAlgebra.lift ℤ (representative n)) := by
    apply FreeLieAlgebra.hom_ext
    intro a
    simp
  have heval : (CompressedPresentation.quotientMap (n + 2) (Seed.RankThree.family n)).comp
      (FreeLieAlgebra.lift ℤ (representative n)) = evaluation n := by
    apply FreeLieAlgebra.hom_ext
    intro a
    simp [evaluation]
  change rawCharacter n (associativeEval (fun a => expansion (representative n a))
    (FreeLieAlgebra.lift ℤ (fun i : Input n => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z)) = _
  rw [associativeEval_lift, hsub, LieHom.comp_apply, rawCharacter_expansion,
    ← Detector.character_quotientMap, ← LieHom.comp_apply, heval]

theorem tensorCharacter_eq_zero_of_evaluation_eq_zero (n : ℕ)
    {z : FreeLieAlgebra ℤ (Input n)} (hz : evaluation n z = 0) :
    tensorCharacter n (expansion z) = 0 := by
  rw [tensorCharacter_expansion, hz, map_zero]

theorem tensorCharacter_polynomial_ne_zero (n : ℕ) (hp : (n + 2).Prime) :
    tensorCharacter n (expansion (polynomial n hp)) ≠ 0 := by
  rw [tensorCharacter_expansion]
  exact character_evaluation_ne_zero n hp

def quotientCharacter (n : ℕ) :
    TruncatedAlgebra.Ring ℤ (Input n) (n + 2) →ₗ[ℤ] Detector.Value n :=
  TruncatedAlgebra.degreeCharacter (n + 2) (tensorCharacter n)

theorem quotientCharacter_polynomial (n : ℕ) (hp : (n + 2).Prime) :
    quotientCharacter n (TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2)
      (expansion (polynomial n hp))) = Detector.character n (Witness.element n hp) := by
  rw [quotientCharacter, TruncatedAlgebra.degreeCharacter_expansion _ _ (polynomial_degree n hp),
    tensorCharacter_expansion, evaluation_polynomial]

theorem exists_detected_group_lift (n : ℕ) (hp : (n + 2).Prime) :
    ∃ g : MagnusModel.Group ℤ (Input n) (n + 2),
      g ∈ lowerCentralSeries (MagnusModel.Group ℤ (Input n) (n + 2)) (n + 1) ∧
        quotientCharacter n (MagnusModel.valueMap ℤ (Input n) (n + 2) g - 1) ≠ 0 := by
  obtain ⟨g, hg, hv⟩ := exists_group_lift n hp
  refine ⟨g, hg, ?_⟩
  rw [hv, add_sub_cancel_left, quotientCharacter_polynomial]
  simpa only [evaluation_polynomial] using character_evaluation_ne_zero n hp

end

end DimTor.Grp.pTor.SeedPolynomial
