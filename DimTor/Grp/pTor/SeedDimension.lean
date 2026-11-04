import DimTor.Grp.pTor.TransferTensor
import DimTor.Grp.pTor.ScaledLift

/-! # A concrete group element in the required dimension subgroup -/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor

def groupMap (n s : ℕ) : FreeGroup (Input n) →* TransferPresentation.Group (marked n) (n + 2) s :=
  Presentation.oldWord (n + 2) (TransferPresentation.markedWord (marked n) s)
    (TransferPresentation.relationWord s)

@[simp]
theorem groupMap_of (n s : ℕ) (a : Input n) :
    groupMap n s (FreeGroup.of a) = TransferPresentation.old (marked n) (n + 2) s a := rfl

theorem groupMap_mem_center (n s : ℕ) {g : FreeGroup (Input n)}
    (hg : g ∈ lowerCentralSeries (FreeGroup (Input n)) (n + 1)) :
    groupMap n s g ∈ Subgroup.center (TransferPresentation.Group (marked n) (n + 2) s) := by
  apply Presentation.oldWord_mem_center _ _ _ (by omega)
  simpa only [show n + 2 - 1 = n + 1 by omega] using hg

theorem exists_dimension_lift (n s : ℕ) (hp : (n + 2).Prime) :
    ∃ g : FreeGroup (Input n), g ∈ lowerCentralSeries (FreeGroup (Input n)) (n + 1) ∧
      Magnus.valueMap ℤ (Input n) (n + 2) g = 1 +
        TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2) (WordCharacters.expansion (polynomial n hp)) ∧
      groupMap n s g ^ (2 * s) ^ 4 ∈
        dimensionSubgroup ℤ (TransferPresentation.Group (marked n) (n + 2) s) (n + 4) := by
  let H := TransferPresentation.Group (marked n) (n + 2) s
  let I := augmentationIdeal ℤ H
  let f : FreeGroup (Input n) →* MonoidAlgebra ℤ H := (MonoidAlgebra.of ℤ H).comp (groupMap n s)
  have hf (g : FreeGroup (Input n)) : f g - 1 ∈ I := of_sub_one_mem_augmentationIdeal ℤ H _
  have he (a : Input n) : (2 * s) ^ 4 • (f (FreeGroup.of a) - 1) ∈ I ^ 2 := by
    have h := (I ^ 2).toAddSubgroup.nsmul_mem
      (TransferPresentation.auxiliary_linear_mem (marked n) (n + 2) s a) (2 * s)
    simpa only [smul_smul, show (2 * s) * (2 * s) ^ 3 = (2 * s) ^ 4 by ring] using h
  obtain ⟨g, hg, hv, hcompare⟩ := TopDegree.exists_free_lift (n + 2) (by omega) f I hf
    ((2 * s) ^ 4) he (polynomial_degree n hp)
  have hg' : g ∈ lowerCentralSeries (FreeGroup (Input n)) (n + 1) := by
    simpa only [show n + 2 - 1 = n + 1 by omega] using hg
  refine ⟨g, hg', hv, ?_⟩
  have hpoly := polynomial_scaled_mem n (n + 2) s hp
  change (2 * s) ^ 4 • FreeLieAlgebra.lift ℤ (fun a => f (FreeGroup.of a) - 1)
    (polynomial n hp) ∈ I ^ (n + 4) at hpoly
  have hlin := (I ^ (n + 4)).add_mem hcompare hpoly
  rw [smul_sub, sub_add_cancel] at hlin
  have hdeg : f g - 1 ∈ I ^ (n + 2) := lowerCentralSeries_map_sub_one f I hf (n + 1) hg'
  have hsq : (f g - 1) * (f g - 1) ∈ I ^ (n + 4) :=
    I.pow_le_pow_right (by omega) (mul_mem_ideal_pow I hdeg hdeg)
  have hpow := pow_sub_one_sub_nsmul_mem (I ^ (n + 4)) (f g) hsq ((2 * s) ^ 4)
  have h := (I ^ (n + 4)).add_mem hpow hlin
  rw [sub_add_cancel] at h
  rw [mem_dimensionSubgroup, map_pow]
  exact h

end

end DimTor.Grp.pTor.SeedPolynomial
