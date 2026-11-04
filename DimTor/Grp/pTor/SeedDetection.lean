import DimTor.Grp.pTor.SeedScalarInputs

/-! # The detecting character kills the required lower-central subgroup -/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters
open Presentation TriangularAction TransferPresentation

theorem action_weightedBase_firstOrder (n : ℕ) (k : Multiplicative ℤ) (i : WeightedInput n)
    (hi : 2 * inputWeight i = 2 + inputCost n i) :
    baseValue n (action (n + 2) (markedWord (marked n) (scaleParameter n))
      (relationWord (scaleParameter n)) k
      (weightedBase (n + 2) (markedWord (marked n) (scaleParameter n))
        (relationWord (scaleParameter n)) i)) - 1 -
      (modulus n : ℤ) ^ inputCost n i • ringInput n i ∈ positive n ^ 2 := by
  let w := markedWord (marked n) (scaleParameter n)
  let r := relationWord (A := Input n) (scaleParameter n)
  have hold (g : FreeGroup (Input n)) :
      baseValue n (action (n + 2) w r k (oldBase (n + 2) g)) =
        Magnus.valueMap ℤ (Input n) (n + 2) g := by
    rw [action_oldBase]
    exact erasedValue_oldBase (n + 2) g
  rcases i with (((a | (b | a)) | ab) | ab) | ((b | a) | ab) <;>
    simp only [inputWeight, inputCost] at hi
  · change baseValue n (action (n + 2) w r k (oldBase (n + 2) (FreeGroup.of a))) - 1 -
      (modulus n : ℤ) ^ 0 • ringInput n (.inl (oldLetter a)) ∈ _
    rw [hold, Magnus.valueMap_of]
    simp only [ringInput, linearInput, oldLetter, expansion_of, pow_zero, one_smul,
      add_sub_cancel_left, sub_self, Submodule.zero_mem]
  · omega
  · omega
  · omega
  · omega
  · change baseValue n (action (n + 2) w r k (oldBase (n + 2) (w (.inl b)))) - 1 -
      (modulus n : ℤ) ^ 2 • ringInput n (.inr (.inl (.inl b))) ∈ _
    rw [hold]
    simp only [ringInput, linearInput, map_smul, map_zsmul, expansion_of, smul_smul,
      scale_power_scalar, natCast_zsmul]
    have h := pow_sub_one_sub_nsmul_mem (positive n ^ 2)
      (Magnus.valueMap ℤ (Input n) (n + 2) (FreeGroup.of b.val))
      (by
        simpa only [pow_two] using (positive n).pow_mem_pow
          (Magnus.valueMap_sub_one_mem ℤ (Input n) (n + 2) (FreeGroup.of b.val)) 2)
      ((2 * scaleParameter n) ^ 2)
    simpa only [w, markedWord, map_pow, Magnus.valueMap_of, add_sub_cancel_left] using h
  · omega
  · change baseValue n (action (n + 2) w r k (oldBase (n + 2) (r ab))) - 1 -
      (modulus n : ℤ) ^ 4 • ringInput n (.inr (.inr ab)) ∈ _
    rw [hold]
    simp only [ringInput, linearInput, map_smul, map_zsmul, map_sub, expansion_of, smul_smul,
      scale_power_scalar, natCast_zsmul]
    exact relationWord_firstOrder n ab

theorem conjugateInput_firstOrder (n : ℕ) (i : TransferGroup n × WeightedInput n)
    (hi : 2 * inputWeight i.2 = 2 + inputCost n i.2) :
    baseValue n (conjugateInput (n + 2) (markedWord (marked n) (scaleParameter n))
      (relationWord (scaleParameter n)) i) - 1 -
      (modulus n : ℤ) ^ inputCost n i.2 • ringInput n i.2 ∈ positive n ^ 2 := by
  have ha := map_conjugate_sub_mem (baseValue n) (positive n) (baseValue_positive n) i.1.left
    (action (n + 2) (markedWord (marked n) (scaleParameter n)) (relationWord (scaleParameter n))
      i.1.right (weightedBase (n + 2) (markedWord (marked n) (scaleParameter n))
        (relationWord (scaleParameter n)) i.2))
  have hb := action_weightedBase_firstOrder n i.1.right i.2 hi
  simpa only [sub_add_sub_cancel] using (positive n ^ 2).add_mem ha hb

def detectingBase (n : ℕ) : Subgroup (TransferBase n) :=
  detectingSubgroup (baseValue n) (positive n) (n + 2)
    (TruncatedAlgebra.positiveIdeal_pow_eq_bot ℤ (Input n) (n + 2))
    (baseValue_positive n) ((modulus n : ℤ) ^ 5) (integerQuotientCharacter n)

theorem lowerCentralSeries_le_detectingBase (n : ℕ) (hp : (n + 2).Prime) :
    lowerCentralSeries (TransferGroup n) (n + 3) ≤ (detectingBase n).map SemidirectProduct.inl := by
  have h := Presentation.lowerCentralSeries_le_weighted (n + 2)
    (markedWord (marked n) (scaleParameter n)) (relationWord (scaleParameter n)) (n + 2)
  apply h.trans
  apply weightedFiltration_le_map
  intro t ht
  exact weighted_word_detected (baseValue n) (positive n) hp.two_le
    (TruncatedAlgebra.positiveIdeal_pow_eq_bot ℤ (Input n) (n + 2))
    (baseValue_positive n) (modulus n) (integerQuotientCharacter n)
    (conjugateInput (n + 2) (markedWord (marked n) (scaleParameter n)) (relationWord (scaleParameter n)))
    (inputWeight ∘ Prod.snd) (inputCost n ∘ Prod.snd)
    (fun i => inputWeight_le_three n i.2) (fun i => inputCost_bound n i.2)
    (conjugateInput_scalar n hp) (ringInput n ∘ Prod.snd) (fun i => ringInput_positive n i.2)
    (conjugateInput_firstOrder n) (ringInput_word_character_dvd n Prod.snd) t ht

theorem oldWord_lowerCentral_character_dvd (n : ℕ) (hp : (n + 2).Prime) (g : FreeGroup (Input n))
    (hg : groupMap n (scaleParameter n) g ∈ lowerCentralSeries (TransferGroup n) (n + 3)) :
    (modulus n : ℤ) ^ 5 ∣ integerQuotientCharacter n
      (Magnus.valueMap ℤ (Input n) (n + 2) g - 1) := by
  obtain ⟨a, ha, he⟩ := lowerCentralSeries_le_detectingBase n hp hg
  have ha' : a = (oldBase (Y := marked n ⊕ Input n) (Z := Input n × Input n) (n + 2)) g :=
    SemidirectProduct.inl_injective he
  subst a
  have hd := ha.2
  change (modulus n : ℤ) ^ 5 ∣ integerQuotientCharacter n
    (erasedValue (n + 2) (oldBase (n + 2) g) - 1) at hd
  rwa [erasedValue_oldBase] at hd

end

end DimTor.Grp.pTor.SeedPolynomial
