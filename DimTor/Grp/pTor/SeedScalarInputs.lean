import DimTor.Grp.pTor.SeedWeightedInputs
import DimTor.Grp.pTor.FirstOrder
import DimTor.Grp.pTor.WeightedDetection

/-! # Scalar divisibility of the transfer words and their conjugates -/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters
open Presentation TriangularAction TransferPresentation

abbrev TransferBase (n : ℕ) := Presentation.Base (Input n) ((marked n) ⊕ Input n)
  (Input n × Input n) (n + 2)

abbrev TransferGroup (n : ℕ) := TransferPresentation.Group (marked n) (n + 2) (scaleParameter n)

def baseValue (n : ℕ) : TransferBase n →* TruncatedAlgebra.Ring ℤ (Input n) (n + 2) :=
  erasedValue (n + 2)

abbrev positive (n : ℕ) := TruncatedAlgebra.positiveIdeal ℤ (Input n) (n + 2)

theorem baseValue_positive (n : ℕ) (g : TransferBase n) : baseValue n g - 1 ∈ positive n :=
  erasedValue_sub_one_mem (n + 2) g

theorem scale_power_dvd (n d : ℕ) : modulus n ^ d ∣ (2 * scaleParameter n) ^ d := by
  rw [scale_eq, mul_pow]
  exact dvd_mul_left _ _

theorem scale_power_scalar (n d : ℕ) :
    (modulus n : ℤ) ^ d * (scaleUnit n : ℤ) ^ d = (((2 * scaleParameter n) ^ d : ℕ) : ℤ) := by
  rw [scale_eq, Nat.cast_pow, Nat.cast_mul, mul_pow, mul_comm]

theorem scale_power_mem_scalarIdeal (n d : ℕ) (P : TruncatedAlgebra.Ring ℤ (Input n) (n + 2)) :
    (2 * scaleParameter n) ^ d • P ∈ scalarIdeal ((modulus n : ℤ) ^ d) := by
  refine ⟨(scaleUnit n : ℤ) ^ d • P, ?_⟩
  rw [smul_smul, scale_power_scalar, natCast_zsmul]

theorem power_mem_scalarCongruence (n : ℕ) (hp : (n + 2).Prime) (d k : ℕ)
    (hk : modulus n ^ d ∣ k) (g : FreeGroup (Input n)) :
    g ^ k ∈ scalarCongruence (Magnus.valueMap ℤ (Input n) (n + 2))
      (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d) := by
  have hk' : (n + 2) ^ ((4 * Seed.RankThree.width n + 2) * d) ∣ k := by
    simpa only [modulus, pow_mul] using hk
  simpa only [modulus, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, pow_mul] using
    scalarIdeal_pow_mem (Magnus.valueMap ℤ (Input n) (n + 2)) (positive n) hp hk'
      g (Magnus.valueMap_sub_one_mem ℤ (Input n) (n + 2) g)

theorem markedWord_scalar (n : ℕ) (hp : (n + 2).Prime) (b : marked n) :
    markedWord (marked n) (scaleParameter n) (.inl b) ∈
      scalarCongruence (Magnus.valueMap ℤ (Input n) (n + 2))
        (positive n ^ (n + 2)) ((modulus n : ℤ) ^ 2) :=
  power_mem_scalarCongruence n hp 2 _ (scale_power_dvd n 2) _

theorem auxiliaryWord_scalar (n : ℕ) (hp : (n + 2).Prime) (a : Input n) :
    markedWord (marked n) (scaleParameter n) (.inr a) ∈
      scalarCongruence (Magnus.valueMap ℤ (Input n) (n + 2))
        (positive n ^ (n + 2)) ((modulus n : ℤ) ^ 3) :=
  power_mem_scalarCongruence n hp 3 _ (scale_power_dvd n 3) _

theorem relationWord_firstOrder (n : ℕ) (ab : Input n × Input n) :
    Magnus.valueMap ℤ (Input n) (n + 2) (relationWord (scaleParameter n) ab) - 1 -
      (2 * scaleParameter n) ^ 4 •
        (TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (generator (ab.1 + ab.2)) -
          TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (generator ab.1) -
          TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (generator ab.2)) ∈ positive n ^ 2 := by
  have h := palindrome_power_firstOrder (Magnus.valueMap ℤ (Input n) (n + 2)) (positive n)
      (Magnus.valueMap_sub_one_mem ℤ (Input n) (n + 2)) (FreeGroup.of (ab.1 + ab.2))
      (FreeGroup.of ab.1) (FreeGroup.of ab.2) (8 * scaleParameter n ^ 4)
  rw [show 2 * (8 * scaleParameter n ^ 4) = (2 * scaleParameter n) ^ 4 by ring] at h
  simp only [Magnus.valueMap_of, add_sub_cancel_left] at h
  exact h

theorem relationWord_scalar (n : ℕ) (hp : (n + 2).Prime) (ab : Input n × Input n) :
    relationWord (scaleParameter n) ab ∈
      scalarCongruence (Magnus.valueMap ℤ (Input n) (n + 2))
        (positive n ^ (n + 2)) ((modulus n : ℤ) ^ 4) := by
  by_cases hn : n = 0
  · subst n
    rw [mem_scalarCongruence_iff]
    have h := relationWord_firstOrder 0 ab
    apply Submodule.mem_sup.mpr
    let P := TruncatedAlgebra.quotientMap ℤ (Input 0) 2 (generator (ab.1 + ab.2)) -
      TruncatedAlgebra.quotientMap ℤ (Input 0) 2 (generator ab.1) -
      TruncatedAlgebra.quotientMap ℤ (Input 0) 2 (generator ab.2)
    refine ⟨_, scale_power_mem_scalarIdeal 0 4 P, _, h, ?_⟩
    change (2 * scaleParameter 0) ^ 4 • P + (_ - (2 * scaleParameter 0) ^ 4 • P) = _
    abel
  · apply power_mem_scalarCongruence n hp 4
    simp only [scaleParameter, if_neg hn]
    exact dvd_mul_left _ _

private theorem scalarCongruence_unit (n : ℕ) (f : TransferBase n →* TruncatedAlgebra.Ring ℤ (Input n) (n + 2))
    (I : Ideal (TruncatedAlgebra.Ring ℤ (Input n) (n + 2))) [I.IsTwoSided] (g : TransferBase n) :
    g ∈ scalarCongruence f I 1 := by
  rw [mem_scalarCongruence_iff]
  apply (show scalarIdeal 1 ≤ scalarIdeal 1 ⊔ I from le_sup_left)
  exact ⟨f g - 1, one_smul _ _⟩

theorem action_weightedBase_scalar (n : ℕ) (hp : (n + 2).Prime) (k : Multiplicative ℤ)
    (i : WeightedInput n) :
    action (n + 2) (markedWord (marked n) (scaleParameter n)) (relationWord (scaleParameter n)) k
      (weightedBase (n + 2) (markedWord (marked n) (scaleParameter n))
        (relationWord (scaleParameter n)) i) ∈
      scalarCongruence (baseValue n) (positive n ^ (n + 2)) ((modulus n : ℤ) ^ inputCost n i) := by
  let w := markedWord (marked n) (scaleParameter n)
  let r := relationWord (A := Input n) (scaleParameter n)
  let f := Magnus.valueMap ℤ (Input n) (n + 2)
  have hgenerator (j : Letter (Input n) ((marked n) ⊕ Input n) (Input n × Input n)) (d : ℕ)
      (hj : erase ((automorphism w r ^ k.toAdd) (FreeGroup.of j)) ∈
        scalarCongruence f (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d)) :
      action (n + 2) w r k (MagnusModel.quotientMap ℤ _ (n + 2) (FreeGroup.of j)) ∈
        scalarCongruence (baseValue n) (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d) := by
    rw [mem_scalarCongruence_iff, action_quotientMap]
    exact (mem_scalarCongruence_iff _ _ _ _).mp hj
  have hcyclic {g x : FreeGroup (Input n)} {d : ℕ}
      (hx : x ∈ Subgroup.zpowers g)
      (hg : g ∈ scalarCongruence f (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d)) :
      x ∈ scalarCongruence f (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d) := by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.zpow_mem _ hg z
  have hold (g : FreeGroup (Input n)) (d : ℕ)
      (hg : g ∈ scalarCongruence f (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d)) :
      action (n + 2) w r k (oldBase (n + 2) g) ∈
        scalarCongruence (baseValue n) (positive n ^ (n + 2)) ((modulus n : ℤ) ^ d) := by
    rw [action_oldBase, mem_scalarCongruence_iff]
    change erasedValue (n + 2) (oldBase (n + 2) g) - 1 ∈ _
    rw [erasedValue_oldBase]
    exact (mem_scalarCongruence_iff _ _ _ _).mp hg
  rcases i with (((a | (b | a)) | ab) | ab) | ((b | a) | ab)
  · exact scalarCongruence_unit n _ _ _
  · exact hgenerator (markedLetter (.inl b)) 2
      (hcyclic (erase_orbit_marked w r (.inl b) k.toAdd) (markedWord_scalar n hp b))
  · exact hgenerator (markedLetter (.inr a)) 3
      (hcyclic (erase_orbit_marked w r (.inr a) k.toAdd) (auxiliaryWord_scalar n hp a))
  · exact hgenerator (terminalLetter ab) 4
      (hcyclic (erase_orbit_terminal w r ab k.toAdd) (relationWord_scalar n hp ab))
  · exact hgenerator (initialLetter ab) 4
      (hcyclic (erase_orbit_initial w r ab k.toAdd) (relationWord_scalar n hp ab))
  · exact hold _ 2 (markedWord_scalar n hp b)
  · exact hold _ 3 (auxiliaryWord_scalar n hp a)
  · exact hold _ 4 (relationWord_scalar n hp ab)

theorem conjugateInput_scalar (n : ℕ) (hp : (n + 2).Prime) (i : TransferGroup n × WeightedInput n) :
    conjugateInput (n + 2) (markedWord (marked n) (scaleParameter n))
      (relationWord (scaleParameter n)) i ∈
      scalarCongruence (baseValue n) (positive n ^ (n + 2)) ((modulus n : ℤ) ^ inputCost n i.2) :=
  (inferInstance : (scalarCongruence (baseValue n) (positive n ^ (n + 2))
    ((modulus n : ℤ) ^ inputCost n i.2)).Normal).conj_mem _
      (action_weightedBase_scalar n hp i.1.right i.2) _

end

end DimTor.Grp.pTor.SeedPolynomial
