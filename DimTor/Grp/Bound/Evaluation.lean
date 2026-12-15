import DimTor.Grp.Bound.Realization
import DimTor.Grp.Bound.IntegralValues

/-!
# Evaluation at the two kinds of increments

A group ring relation modulo `I^N` can be tested against a logarithm of either
substitution. The linear substitution gives zero logarithm on a commutator
product. Comparing the evaluations of the error `E - W` gives the last-layer
identity without choosing a homogeneous representative of that error.
-/

namespace DimTor.Grp.Bound

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MonoidAlgebra (of lift lift_of)

variable {G H X ι : Type*} [Group G] [Group H] [Fintype ι]

/-- The signed tuple represents `w - 1` up to augmentation degree `N`. -/
def Relation (N : ℕ) (z : ι → ℤ) (U : ι → G) (w : G) : Prop :=
  (∑ i, (z i : ℚ) • of ℚ G (U i)) - (of ℚ G w - 1) ∈ augmentationIdeal ℚ G ^ N

namespace Relation

variable {N : ℕ} {z : ι → ℤ}

theorem map {U : ι → G} {w : G} (h : Relation N z U w) (r : G →* H) :
    Relation N z (fun i => r (U i)) (r w) := by
  have he := induced_mem r h
  simpa only [map_sub, map_sum, map_smul, induced_of, map_one] using he

theorem test {U : ι → G} {w : G} (h : Relation N z U w)
    {A : Type*} [Ring A] [Algebra ℚ A] {J : Ideal A} (hJ : J ^ N = ⊥)
    {f : G → A} (hf : Filtered J f) : ∑ i, (z i : ℚ) • f (U i) = f w - f 1 := by
  have he := hf.vanishes hJ h
  simpa only [map_sub, map_sum, map_smul, extend_of, extend_one, sub_eq_zero] using he

variable {U : ι → FreeGroup X} {w : FreeGroup X}

theorem full (h : Relation N z U w) (m : ℕ) :
    lift ℚ _ _ (fullWord N U) (series N m z FreeGroup.of) = rho _ N (w ^ m) := by
  have hl := h.test (pos_pow (FreeGroup X) N) ((rho_filtered _ N).log N)
  rw [map_one, logN_one, sub_zero] at hl
  have he : ∀ g, lift ℚ _ _ (fullWord N U) (of ℚ _ g) - 1 ∈ pos (FreeGroup X) N := by
    intro g
    rw [lift_of]
    exact fullWord_near _ _ _
  rw [map_series _ (pos_pow _ N) he, logSum]
  simp only [lift_of, fullWord_of, hl]
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul (nil_of_mem (pos_pow _ N)
    (logN_mem (rho_sub_one (FreeGroup X) N w) N)), exp_logN (pos_pow _ N) (rho_sub_one _ N w),
    map_pow]

theorem linear (h : Relation N z U w) (hw : w ∈ lowerCentralSeries (FreeGroup X) 1) (m : ℕ) :
    lift ℚ _ _ (linearWord N U) (series N m z FreeGroup.of) = 1 := by
  have hf : Filtered (pos (FreeGroup X) N) (linearValue N) :=
    linearValue_filtered N (MonoidHom.id _)
  have hl := h.test (pos_pow _ N) (hf.log N)
  have hw' : linearValue N w = 1 := by rw [linearValue, linearPart_central hw, map_zero, add_zero]
  have h1 : linearValue N (1 : FreeGroup X) = 1 := by
    rw [linearValue, linearPart_one, map_zero, add_zero]
  rw [hw', h1, sub_self] at hl
  have he : ∀ g, lift ℚ _ _ (linearWord N U) (of ℚ _ g) - 1 ∈ pos (FreeGroup X) N := by
    intro g
    rw [lift_of]
    exact linearWord_near _ _ _
  rw [map_series _ (pos_pow _ N) he, logSum]
  simp only [lift_of, linearWord_of, hl, smul_zero, IsNilpotent.exp_zero]

theorem compare {d m : ℕ} {W : FreeGroup ι}
    (h : Relation (d + 1) z U w) (hw : w ∈ lowerCentralSeries (FreeGroup X) 1)
    (hW : series (d + 1) m z FreeGroup.of - of ℚ _ W ∈ augmentationIdeal ℚ (FreeGroup ι) ^ d) :
    rho _ (d + 1) (w ^ m) - fullWord (d + 1) U W ∈ pos (FreeGroup X) (d + 1) ^ d ∧
      rho _ (d + 1) (w ^ m) - fullWord (d + 1) U W = 1 - linearWord (d + 1) U W := by
  have hm := lift_mem _ _ (fullWord_near (d + 1) U) hW
  have he := last_substitution U hW
  rw [map_sub, h.full m, lift_of] at hm he
  rw [map_sub, h.linear hw m, lift_of] at he
  exact ⟨hm, he⟩

end Relation

end

end DimTor.Grp.Bound
