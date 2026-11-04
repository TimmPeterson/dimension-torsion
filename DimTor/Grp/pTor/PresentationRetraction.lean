import DimTor.Grp.pTor.PresentationWeights
import DimTor.Grp.pTor.TriangularOrbits

/-! # Retraction to the old Magnus alphabet -/

namespace DimTor.Grp.pTor.Presentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TriangularAction

variable {X Y Z : Type*} (c : ℕ) (w : Y → FreeGroup X) (r : Z → FreeGroup X)

def retractBase : Base X Y Z c →* MagnusModel.Group ℤ X c :=
  MagnusModel.map ℤ _ c X erase

def erasedValue : Base X Y Z c →* TruncatedAlgebra.Ring ℤ X c :=
  (MagnusModel.valueMap ℤ X c).comp (retractBase c)

@[simp]
theorem erasedValue_quotientMap (g : FreeGroup (Letter X Y Z)) :
    erasedValue c (MagnusModel.quotientMap ℤ _ c g) = Magnus.valueMap ℤ X c (erase g) := rfl

theorem erasedValue_sub_one_mem (g : Base X Y Z c) :
    erasedValue c g - 1 ∈ TruncatedAlgebra.positiveIdeal ℤ X c := by
  obtain ⟨g, rfl⟩ := MagnusModel.quotientMap_surjective ℤ _ c g
  exact Magnus.valueMap_sub_one_mem ℤ X c (erase g)

def oldBase : FreeGroup X →* Base X Y Z c := (MagnusModel.quotientMap ℤ _ c).comp oldMap

@[simp]
theorem erasedValue_oldBase (g : FreeGroup X) :
    erasedValue c (oldBase (Y := Y) (Z := Z) c g) = Magnus.valueMap ℤ X c g := by
  change Magnus.valueMap ℤ X c (erase (oldMap g)) = _
  rw [erase_oldMap]

def weightedBase : WeightedLetter X Y Z → Base X Y Z c
  | .inl i => MagnusModel.quotientMap ℤ _ c (FreeGroup.of i)
  | .inr (.inl y) => oldBase c (w y)
  | .inr (.inr z) => oldBase c (r z)

@[simp]
theorem inl_weightedBase (i : WeightedLetter X Y Z) :
    (SemidirectProduct.inl : Base X Y Z c →* Group c w r) (weightedBase c w r i) =
      weightedInput c w r i := by
  rcases i with i | (y | z) <;> rfl

def conjugateBase (a : Group c w r) (b : Base X Y Z c) : Base X Y Z c :=
  a.left * action c w r a.right b * a.left⁻¹

theorem inl_conjugateBase (a : Group c w r) (b : Base X Y Z c) :
    (SemidirectProduct.inl : Base X Y Z c →* Group c w r) (conjugateBase c w r a b) =
      a * SemidirectProduct.inl b * a⁻¹ := by
  rw [conjugateBase, map_mul, map_mul, map_inv, SemidirectProduct.inl_aut]
  calc
    _ = (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right) * SemidirectProduct.inl b *
        (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right)⁻¹ := by
      simp only [mul_inv_rev, map_inv, mul_assoc]
    _ = _ := by rw [SemidirectProduct.inl_left_mul_inr_right]

theorem action_quotientMap (a : Multiplicative ℤ) (g : FreeGroup (Letter X Y Z)) :
    action c w r a (MagnusModel.quotientMap ℤ _ c g) =
      MagnusModel.quotientMap ℤ _ c ((automorphism w r ^ a.toAdd) g) :=
  (automorphism_zpow_natural (MagnusModel.quotientMap ℤ _ c) (automorphism w r)
    (MagnusModel.automorphism ℤ _ c (automorphism w r))
    (fun _ => rfl) a.toAdd g).symm

theorem action_oldBase (a : Multiplicative ℤ) (g : FreeGroup X) :
    action c w r a (oldBase (Y := Y) (Z := Z) c g) = oldBase c g := by
  change action c w r a (MagnusModel.quotientMap ℤ _ c (oldMap g)) = _
  rw [action_quotientMap, zpow_apply_of_fixed _ (automorphism_oldMap w r g)]
  rfl

def conjugateInput (i : Group c w r × WeightedLetter X Y Z) : Base X Y Z c :=
  conjugateBase c w r i.1 (weightedBase c w r i.2)

theorem inl_conjugateInput :
    (SemidirectProduct.inl : Base X Y Z c →* Group c w r) ∘ conjugateInput c w r =
      WeightedWords.letterValue (weightedInput c w r) := by
  funext i
  rw [Function.comp_apply, conjugateInput, inl_conjugateBase, inl_weightedBase]
  rfl

theorem weightedFiltration_le_map (K : Subgroup (Base X Y Z c)) (m : ℕ)
    (hK : ∀ t : FreeMagma (Group c w r × WeightedLetter X Y Z),
      m ≤ DimTor.Lie.pTor.Dynkin.weight (inputWeight ∘ Prod.snd) t →
        Words.eval (conjugateInput c w r) t ∈ K) :
    weightedFiltration c w r m ≤ K.map SemidirectProduct.inl := by
  apply (K.map SemidirectProduct.inl).closure_le.mpr
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨Words.eval (conjugateInput c w r) t, hK t ht, ?_⟩
  rw [Words.map_eval, inl_conjugateInput]

end

end DimTor.Grp.pTor.Presentation
