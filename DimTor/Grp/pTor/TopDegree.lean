import DimTor.Grp.pTor.MagnusModel
import DimTor.Grp.pTor.PowerLinearization

/-! # Realizing homogeneous Lie polynomials in the top group degree -/

namespace DimTor.Grp.pTor.TopDegree

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters TruncatedAlgebra

variable (X : Type*) (c : ℕ)

theorem expansion_mem_degreeIdeal {z : FreeLieAlgebra ℤ X}
    (hz : z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma X | t.length = c})) : expansion z ∈ degreeIdeal ℤ X c := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    change t.length = c at ht
    change FreeLieAlgebra.lift ℤ generator (Dynkin.eval (FreeLieAlgebra.of ℤ) t) ∈ _
    rw [Dynkin.lift_eval]
    simpa only [ht] using DimTor.Lie.nTor.WordLength.eval_mem
      (generator (R := ℤ)) (fun x => DimTor.Lie.nTor.WordLength.generator_mem x) t
  | zero => simpa only [map_zero] using (degreeIdeal ℤ X c).zero_mem
  | add z z' _ _ hz hz' =>
    rw [map_add]
    exact (degreeIdeal ℤ X c).add_mem hz hz'
  | smul r z _ hz =>
    rw [map_smul]
    exact (lengthAtLeast (R := ℤ) (X := X) c).smul_mem r hz

theorem quotientMap_mul_eq_zero (hc : 0 < c) {P Q : Algebra ℤ X}
    (hP : P ∈ degreeIdeal ℤ X c) (hQ : Q ∈ degreeIdeal ℤ X c) :
    quotientMap ℤ X c P * quotientMap ℤ X c Q = 0 := by
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact degreeIdeal_antitone ℤ X (by omega : c + 1 ≤ c + c) (mul_mem_lengthAtLeast hP hQ)

/-- The Magnus model realizes an integral homogeneous Lie polynomial by a top-degree
group element. Its representation is exact, so no choice of a Hall basis is needed. -/
theorem exists_lift (hc : 0 < c) {z : FreeLieAlgebra ℤ X}
    (hz : z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma X | t.length = c})) :
    ∃ g : MagnusModel.Group ℤ X c,
      g ∈ lowerCentralSeries (MagnusModel.Group ℤ X c) (c - 1) ∧
        MagnusModel.valueMap ℤ X c g = 1 + quotientMap ℤ X c (expansion z) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    change t.length = c at ht
    refine ⟨MagnusModel.quotientMap ℤ X c (Words.eval FreeGroup.of t), ?_, ?_⟩
    · apply lowerCentralSeries.map (MagnusModel.quotientMap ℤ X c) (c - 1)
      apply Subgroup.mem_map_of_mem
      simpa only [ht] using Words.eval_mem_lowerCentralSeries_length FreeGroup.of t
    · rw [MagnusModel.valueMap_quotientMap]
      have he : expansion (Dynkin.eval (FreeLieAlgebra.of ℤ) t) = Dynkin.expand (R := ℤ) t := by
        change FreeLieAlgebra.lift ℤ generator (Dynkin.eval (FreeLieAlgebra.of ℤ) t) = _
        rw [Dynkin.lift_eval]
        rfl
      rw [he]
      exact (sub_eq_iff_eq_add.mp (Magnus.top_word ℤ X c t ht)).trans (add_comm _ _)
  | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | add z z' hz hz' ih ih' =>
    obtain ⟨g, hg, hv⟩ := ih
    obtain ⟨g', hg', hv'⟩ := ih'
    refine ⟨g * g', (lowerCentralSeries _ _).mul_mem hg hg', ?_⟩
    rw [map_mul, hv, hv']
    simp only [map_add]
    have hprod := quotientMap_mul_eq_zero X c hc
      (expansion_mem_degreeIdeal X c hz) (expansion_mem_degreeIdeal X c hz')
    calc
      _ = 1 + (quotientMap ℤ X c (expansion z) + quotientMap ℤ X c (expansion z')) +
          quotientMap ℤ X c (expansion z) * quotientMap ℤ X c (expansion z') := by noncomm_ring
      _ = _ := by rw [hprod, add_zero]
  | smul r z hz ih =>
    obtain ⟨g, hg, hv⟩ := ih
    refine ⟨g ^ r, (lowerCentralSeries _ _).zpow_mem hg r, ?_⟩
    have hd : MagnusModel.valueMap ℤ X c g - 1 = quotientMap ℤ X c (expansion z) := by
      rw [hv, add_sub_cancel_left]
    have hsq : (MagnusModel.valueMap ℤ X c g - 1) * (MagnusModel.valueMap ℤ X c g - 1) = 0 := by
      rw [hd]
      exact quotientMap_mul_eq_zero X c hc
        (expansion_mem_degreeIdeal X c hz) (expansion_mem_degreeIdeal X c hz)
    have hp := map_zpow_sub_one_of_square_zero (MagnusModel.valueMap ℤ X c) g hsq r
    rw [hd] at hp
    calc
      _ = 1 + r • quotientMap ℤ X c (expansion z) :=
        (sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)
      _ = _ := by simp only [map_smul, map_zsmul]

end

end DimTor.Grp.pTor.TopDegree
