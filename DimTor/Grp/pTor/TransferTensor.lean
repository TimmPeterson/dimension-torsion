import DimTor.Grp.pTor.TransferPresentation
import DimTor.Grp.pTor.ScaledTensorEvaluation
import DimTor.Grp.pTor.SeedPolynomial
import DimTor.Lie.pTor.WitnessDimension

/-! # Transferring the two-marked tensor identity to the group ring -/

namespace DimTor.Grp.pTor.TransferPresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor
open scoped BigOperators

variable {A : Type*} [AddCommGroup A] (B : Set A) (c s n : ℕ)

def tensorMap : TensorAlgebra ℤ A →ₗ[ℤ]
    Algebra B c s ⧸ augmentationIdeal ℤ (Group B c s) ^ (n + 2) :=
  ScaledTensorEvaluation.tensorMap (augmentationIdeal ℤ (Group B c s)) n
    (((2 * s) ^ 4 : ℕ) : ℤ) (difference B c s) (difference_mem B c s)
      (by simpa only [natCast_zsmul] using additive_relation_mem B c s)

theorem tensorMap_bilinear (f : Fin n → A) (x y : A) (hx : x ∈ B) (hy : y ∈ B) :
    tensorMap B c s (n + 2) (SymmetricTail.bilinear (n + 2) f x y) = 0 := by
  classical
  let I := augmentationIdeal ℤ (Group B c s)
  let d := difference B c s
  let P := primeTensor (n + 2) (none : WedgeLift.Alphabet n)
  let α : ℤ := ((2 * s) ^ 2 : ℕ)
  let v := WedgeLift.inputs (d x) (d y) (d ∘ f)
  let v' := WedgeLift.inputs (α • d x) (α • d y) (d ∘ f)
  have hP (xs : FreeMonoid (WedgeLift.Alphabet n)) (hxs : xs ∈ P.support) :
      xs.toList.length = n + 2 := by
    have h := congrArg Multiset.card (primeTensor_support (n + 2) (none : WedgeLift.Alphabet n) xs hxs)
    simpa only [Multiset.coe_card, Finset.card_val, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, Nat.add_assoc] using h
  have hscale : (((2 * s) ^ 4 : ℕ) : ℤ) • associativeEval v P = associativeEval v' P := by
    let F := multilinearEval (A := Algebra B c s) P
      (primeTensor_support (n + 2) (none : WedgeLift.Alphabet n))
    have ha := F.map_update_smul (WedgeLift.inputs (d x) (α • d y) (d ∘ f)) none α (d x)
    have hb := F.map_update_smul v (some none) α (d y)
    simp only [SymmetricTail.update_inputs_first] at ha
    simp only [v, SymmetricTail.update_inputs_second] at hb
    rw [hb, smul_smul] at ha
    have he : α * α = (((2 * s) ^ 4 : ℕ) : ℤ) := by dsimp only [α]; norm_cast; ring
    rw [he] at ha
    exact ha.symm
  let w : WedgeLift.Alphabet n → ℕ := WedgeLift.inputs 2 2 (fun _ => 1)
  have hv (i : WedgeLift.Alphabet n) : v' i ∈ I ^ w i := by
    rcases i with _ | (_ | i)
    · simpa only [v', w, WedgeLift.inputs, α, natCast_zsmul] using marked_linear_mem B c s ⟨x, hx⟩
    · simpa only [v', w, WedgeLift.inputs, α, natCast_zsmul] using marked_linear_mem B c s ⟨y, hy⟩
    · simpa only [v', w, WedgeLift.inputs, Submodule.pow_one] using difference_mem B c s (f i)
  have hweight : (∑ i : WedgeLift.Alphabet n, w i) = n + 4 := by
    simp [w, Fintype.sum_option, WedgeLift.inputs, Nat.add_comm, Nat.add_left_comm]
  have hfil : associativeEval v' P ∈ I ^ (n + 4) :=
    associativeEval_mem_ideal_pow I v' w hv P (n + 4) (fun xs hxs => by
      rw [sum_weights_of_multidegree_univ w xs (primeTensor_support _ _ xs hxs), hweight])
  rw [SymmetricTail.bilinear_apply, primeTensorEvaluation_apply]
  change ScaledTensorEvaluation.tensorMap I (n + 2) (((2 * s) ^ 4 : ℕ) : ℤ) d _ _
    (associativeEval (fun i => TensorAlgebra.ι ℤ (WedgeLift.inputs x y f i)) P) = 0
  rw [ScaledTensorEvaluation.tensorMap_associativeEval _ _ _ _ _ _ _ P hP]
  have hv' : d ∘ WedgeLift.inputs x y f = v := by
    funext i
    rcases i with _ | (_ | i) <;> rfl
  rw [hv', hscale]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hfil

end

end DimTor.Grp.pTor.TransferPresentation

namespace DimTor.Grp.pTor.SeedPolynomial

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor

abbrev marked (n : ℕ) : Set (Input n) :=
  LieModule.lowerCentralSeries ℤ (Input n) (Input n) 1

theorem tensorMap_twoMarked (n c s : ℕ) (r : Fin (Seed.RankThree.width n)) :
    TransferPresentation.tensorMap (marked n) c s (n + 2) (Witness.twoMarked n r) = 0 := by
  rw [Witness.twoMarked, map_smul, map_sub]
  have h₁ := TransferPresentation.tensorMap_bilinear (marked n) c s n
    (fun i => Witness.oldValue n none (Witness.context n (some r) i)) _ _
    (Witness.rhoValue_mem n r (Seed.RankThree.family n (some r)).left)
    (Witness.alphaValue_mem n (some r) (Seed.RankThree.family n (some r)).right)
  have h₂ := TransferPresentation.tensorMap_bilinear (marked n) c s n
    (fun i => Witness.oldValue n none (Witness.context n (some r) i)) _ _
    (Witness.rhoValue_mem n r (Seed.RankThree.family n (some r)).right)
    (Witness.alphaValue_mem n (some r) (Seed.RankThree.family n (some r)).left)
  calc
    _ = (Seed.RankThree.family n (some r)).coefficient • (0 - 0) :=
      congrArg ((Seed.RankThree.family n (some r)).coefficient • ·) (congrArg₂ (· - ·) h₁ h₂)
    _ = 0 := by simp

theorem polynomial_scaled_mem (n c s : ℕ) (hp : (n + 2).Prime) :
    (2 * s) ^ 4 • FreeLieAlgebra.lift ℤ (TransferPresentation.difference (marked n) c s)
      (polynomial n hp) ∈ augmentationIdeal ℤ (TransferPresentation.Group (marked n) c s) ^ (n + 4) := by
  have h := congrArg (TransferPresentation.tensorMap (marked n) c s (n + 2)) (tensor_polynomial n hp)
  rw [map_sum] at h
  simp only [tensorMap_twoMarked, Finset.sum_const_zero] at h
  let I := augmentationIdeal ℤ (TransferPresentation.Group (marked n) c s)
  let d := TransferPresentation.difference (marked n) c s
  have hmap := ScaledTensorEvaluation.tensorMap_lift I (n + 2) (((2 * s) ^ 4 : ℕ) : ℤ) d
    (TransferPresentation.difference_mem (marked n) c s)
    (by simpa only [natCast_zsmul] using TransferPresentation.additive_relation_mem (marked n) c s)
    id (polynomial_degree n hp)
  change TransferPresentation.tensorMap (marked n) c s (n + 2)
    (FreeLieAlgebra.lift ℤ (TensorAlgebra.ι ℤ) (polynomial n hp)) =
      Ideal.Quotient.mk _ ((((2 * s) ^ 4 : ℕ) : ℤ) • FreeLieAlgebra.lift ℤ d (polynomial n hp)) at hmap
  rw [hmap] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [natCast_zsmul] using h)

end DimTor.Grp.pTor.SeedPolynomial
