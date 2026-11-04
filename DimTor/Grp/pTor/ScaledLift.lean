import DimTor.Grp.pTor.TopDegree
import DimTor.Grp.pTor.ScaledLeadingTerm

/-! # A homogeneous group lift with a scaled augmentation comparison -/

namespace DimTor.Grp.pTor.TopDegree

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters TruncatedAlgebra

variable {X S : Type*} [Ring S]

theorem exists_free_lift (c : ℕ) (hc : 2 ≤ c) (f : FreeGroup X →* S)
    (I : Ideal S) [I.IsTwoSided] (hf : ∀ g, f g - 1 ∈ I) (e : ℕ)
    (he : ∀ i, e • (f (FreeGroup.of i) - 1) ∈ I ^ 2)
    {z : FreeLieAlgebra ℤ X} (hz : z ∈ Submodule.span ℤ
      (Dynkin.eval (FreeLieAlgebra.of ℤ) '' {t : FreeMagma X | t.length = c})) :
    ∃ g : FreeGroup X, g ∈ lowerCentralSeries (FreeGroup X) (c - 1) ∧
      Magnus.valueMap ℤ X c g = 1 + quotientMap ℤ X c (expansion z) ∧
        e • (f g - 1 - FreeLieAlgebra.lift ℤ (fun i => f (FreeGroup.of i) - 1) z) ∈ I ^ (c + 2) := by
  have hdeg {g : FreeGroup X} (hg : g ∈ lowerCentralSeries (FreeGroup X) (c - 1)) :
      f g - 1 ∈ I ^ c := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ c by omega)] using
      lowerCentralSeries_map_sub_one f I hf (c - 1) hg
  have hprod {g g' : FreeGroup X}
      (hg : g ∈ lowerCentralSeries (FreeGroup X) (c - 1))
      (hg' : g' ∈ lowerCentralSeries (FreeGroup X) (c - 1)) :
      (f g - 1) * (f g' - 1) ∈ I ^ (c + 2) :=
    I.pow_le_pow_right (by omega) (mul_mem_ideal_pow I (hdeg hg) (hdeg hg'))
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    change t.length = c at ht
    refine ⟨Words.eval FreeGroup.of t, ?_, ?_, ?_⟩
    · simpa only [ht] using Words.eval_mem_lowerCentralSeries_length FreeGroup.of t
    · have hx : expansion (Dynkin.eval (FreeLieAlgebra.of ℤ) t) = Dynkin.expand (R := ℤ) t := by
        change FreeLieAlgebra.lift ℤ generator (Dynkin.eval (FreeLieAlgebra.of ℤ) t) = _
        rw [Dynkin.lift_eval]
        rfl
      rw [hx]
      exact (sub_eq_iff_eq_add.mp (Magnus.top_word ℤ X c t ht)).trans (add_comm _ _)
    · simpa only [Dynkin.lift_eval, ht] using scaled_map_word_sub_lie_mem f I hf FreeGroup.of e he t
  | zero => exact ⟨1, Subgroup.one_mem _, by simp, by simp⟩
  | add z z' hz hz' ih ih' =>
    obtain ⟨g, hg, hv, ha⟩ := ih
    obtain ⟨g', hg', hv', ha'⟩ := ih'
    refine ⟨g * g', (lowerCentralSeries _ _).mul_mem hg hg', ?_, ?_⟩
    · rw [map_mul, hv, hv']
      simp only [map_add]
      have hp := quotientMap_mul_eq_zero X c (by omega)
        (expansion_mem_degreeIdeal X c hz) (expansion_mem_degreeIdeal X c hz')
      calc
        _ = 1 + (quotientMap ℤ X c (expansion z) + quotientMap ℤ X c (expansion z')) +
            quotientMap ℤ X c (expansion z) * quotientMap ℤ X c (expansion z') := by noncomm_ring
        _ = _ := by rw [hp, add_zero]
    · have h := (I ^ (c + 2)).add_mem ((I ^ (c + 2)).add_mem ha ha')
        ((I ^ (c + 2)).toAddSubgroup.nsmul_mem (hprod hg hg') e)
      rw [map_mul, map_add]
      convert h using 1
      simp only [← smul_add]
      congr 1
      noncomm_ring
  | smul r z hz ih =>
    obtain ⟨g, hg, hv, ha⟩ := ih
    refine ⟨g ^ r, (lowerCentralSeries _ _).zpow_mem hg r, ?_, ?_⟩
    · have hd : Magnus.valueMap ℤ X c g - 1 = quotientMap ℤ X c (expansion z) := by
        rw [hv, add_sub_cancel_left]
      have hsq : (Magnus.valueMap ℤ X c g - 1) * (Magnus.valueMap ℤ X c g - 1) = 0 := by
        rw [hd]
        exact quotientMap_mul_eq_zero X c (by omega)
          (expansion_mem_degreeIdeal X c hz) (expansion_mem_degreeIdeal X c hz)
      have hp := map_zpow_sub_one_of_square_zero (Magnus.valueMap ℤ X c) g hsq r
      rw [hd] at hp
      calc
        _ = 1 + r • quotientMap ℤ X c (expansion z) :=
          (sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)
        _ = _ := by simp only [map_smul, map_zsmul]
    · have hp := map_zpow_sub_one_sub_zsmul_mem f (I ^ (c + 2)) g (hprod hg hg) r
      have h := (I ^ (c + 2)).add_mem ((I ^ (c + 2)).toAddSubgroup.nsmul_mem hp e)
        ((I ^ (c + 2)).toAddSubgroup.zsmul_mem ha r)
      rw [map_smul]
      convert h using 1
      simp only [smul_sub, smul_comm e r]
      abel

end

end DimTor.Grp.pTor.TopDegree
