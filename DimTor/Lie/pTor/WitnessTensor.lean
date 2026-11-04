import DimTor.Lie.pTor.Witness
import DimTor.Lie.pTor.SymmetricTail
import DimTor.Lie.pTor.PolynomialRelations
import DimTor.Lie.pTor.RootTensorIdentity

/-! # The two-marked-input tensor expression of the concrete witness -/

namespace DimTor.Lie.pTor.Witness

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Seed.RankThree

def oldValue (n : ℕ) (b : Block n) (i : Fin 3) : Example n :=
  CompressedPresentation.quotientMap (n + 2) (family n) (FreeLieAlgebra.of ℤ (oldLetter b i))

def alphaValue (n : ℕ) (b : Block n) (i : Fin 3) : Example n :=
  CompressedPresentation.quotientMap (n + 2) (family n)
    (CompressedPresentation.marked (.inl (b, i)))

def rhoValue (n : ℕ) (r : Fin (width n)) (i : Fin 3) : Example n :=
  CompressedPresentation.quotientMap (n + 2) (family n)
    (CompressedPresentation.marked (.inr (r, i)))

def tensorPairing (n : ℕ) (b : Block n) :
    Example n →ₗ[ℤ] Example n →ₗ[ℤ] TensorAlgebra ℤ (Example n) :=
  SymmetricTail.bilinear (n + 2) (fun i => oldValue n none (context n b i))

def remainder (n : ℕ) (b : Block n) : TensorAlgebra ℤ (Example n) :=
  (family n b).coefficient •
    (tensorPairing n b (alphaValue n b (family n b).left) (oldValue n none (family n b).right) -
      tensorPairing n b (alphaValue n b (family n b).right) (oldValue n none (family n b).left))

def twoMarked (n : ℕ) (r : Fin (width n)) : TensorAlgebra ℤ (Example n) :=
  (family n (some r)).coefficient •
    (tensorPairing n (some r) (rhoValue n r (family n (some r)).left)
        (alphaValue n (some r) (family n (some r)).right) -
      tensorPairing n (some r) (rhoValue n r (family n (some r)).right)
        (alphaValue n (some r) (family n (some r)).left))

def tensorEvaluation (n : ℕ) : FreeLieAlgebra ℤ (Letter n) →ₗ⁅ℤ⁆ TensorAlgebra ℤ (Example n) :=
  FreeLieAlgebra.lift ℤ (fun i => TensorAlgebra.ι ℤ
    (CompressedPresentation.quotientMap (n + 2) (family n) (FreeLieAlgebra.of ℤ i)))

theorem term_tensor (n : ℕ) (hp : (n + 2).Prime) (b l r : Block n) :
    tensorEvaluation n (term n hp b l r) = (family n b).coefficient •
      (tensorPairing n b (oldValue n l (family n b).left) (oldValue n r (family n b).right) -
        tensorPairing n b (oldValue n r (family n b).right) (oldValue n l (family n b).left)) := by
  have h := SymmetricTail.lift_tensor hp
    (fun i => CompressedPresentation.quotientMap (n + 2) (family n) (FreeLieAlgebra.of ℤ i))
    (oldLetter l (family n b).left) (oldLetter r (family n b).right)
    (fun i => oldLetter none (context n b i))
  rw [associativeEval_lift] at h
  exact (map_smul (tensorEvaluation n) _ _).trans (congrArg ((family n b).coefficient • ·) h)

theorem old_root_relation (n : ℕ) (b : Block n) (i : Fin 3) :
    (n + 2 : ℤ) ^ CompressedPresentation.rootExponent b • oldValue n b i = alphaValue n b i :=
  CompressedPresentation.root_relation (n + 2) (family n) (b, i)

theorem mixed_value_relation (n : ℕ) (r : Fin (width n)) (i : Fin 3) :
    (n + 2 : ℤ) ^ width n • alphaValue n (some r) i -
      (n + 2 : ℤ) ^ (width n - RootTable.depth r) • alphaValue n none i =
        (n + 2 : ℤ) ^ (3 * width n + 1 - 2 * RootTable.depth r) • rhoValue n r i := by
  have hm : RootPresentation.mixedRelation (n + 2) r i ∈ RootPresentation.relations (n + 2) (family n) :=
    Submodule.subset_span (Or.inl (Or.inr ⟨(r, i), rfl⟩))
  have h := CompressedPresentation.marked_relation (n + 2) (family n) _ hm
  simp only [RootPresentation.mixedRelation, map_sub, map_smul,
    CompressedPresentation.markedLinear_alpha, CompressedPresentation.markedLinear_rho] at h
  exact sub_eq_zero.mp h

theorem top_value_relation (n : ℕ) (d : Fin 3 →₀ ℕ) :
    (∑ i : Fin 3, ((family n none).row i).coeff d •
      ((n + 2 : ℤ) ^ width n • alphaValue n none i)) =
    ∑ r : Fin (width n), ∑ i : Fin 3, ((family n (some r)).row i).coeff d •
      ((n + 2 : ℤ) ^ (width n + RootTable.depth r) • alphaValue n (some r) i) := by
  have hm : RootPresentation.topRelation (n + 2) (family n) d ∈
      RootPresentation.relations (n + 2) (family n) :=
    Submodule.subset_span (Or.inr ⟨d, rfl⟩)
  have h := CompressedPresentation.marked_relation (n + 2) (family n) _ hm
  simp only [RootPresentation.topRelation, map_sub, map_sum, map_smul,
    CompressedPresentation.markedLinear_alpha] at h
  have hc (r s : ℤ) (x : Example n) : (r * s) • x = s • (r • x) := by
    rw [mul_comm r s, mul_smul]
  simpa only [hc] using sub_eq_zero.mp h

theorem row_pairing (n : ℕ) (hp : (n + 2).Prime) (b : Block n) :
    (∑ i : Fin 3, SymmetricTail.polynomialLinear (n + 2) (oldValue n none)
      ((family n b).row i) (alphaValue n b i)) = remainder n b :=
  SymmetricTail.row_pairing hp (family n b) (oldValue n none) (alphaValue n b)
    (context n b) (context_spec n b)

theorem remainders_cancel (n : ℕ) (hp : (n + 2).Prime) :
    (n + 2 : ℤ) ^ width n • remainder n none =
      ∑ r : Fin (width n), (n + 2 : ℤ) ^ (width n + RootTable.depth r) • remainder n (some r) := by
  have h := sum_polynomial_pairing_eq_of_coeff
    (SymmetricTail.polynomialLinear (n + 2) (oldValue n none))
    (fun i : Fin 3 => (family n none).row i)
    (fun i => (n + 2 : ℤ) ^ width n • alphaValue n none i)
    (fun ri : Fin (width n) × Fin 3 => (family n (some ri.1)).row ri.2)
    (fun ri => (n + 2 : ℤ) ^ (width n + RootTable.depth ri.1) • alphaValue n (some ri.1) ri.2)
    (fun d => by simpa only [Fintype.sum_prod_type] using top_value_relation n d)
  simp only [map_smul, Fintype.sum_prod_type, ← Finset.smul_sum, row_pairing n hp] at h
  exact h

theorem top_tensor (n : ℕ) (hp : (n + 2).Prime) :
    tensorEvaluation n ((n + 2 : ℤ) ^ (4 * width n + 1) • term n hp none none none) =
      (n + 2 : ℤ) ^ width n • remainder n none := by
  have hpair (i j : Fin 3) :
      (n + 2 : ℤ) ^ (3 * width n + 1) • tensorPairing n none (oldValue n none i) (oldValue n none j) =
        tensorPairing n none (alphaValue n none i) (oldValue n none j) := by
    calc
      _ = tensorPairing n none
          ((n + 2 : ℤ) ^ (3 * width n + 1) • oldValue n none i) (oldValue n none j) := by simp
      _ = _ := by
        simpa only [CompressedPresentation.rootExponent] using
          congrArg (fun z => tensorPairing n none z (oldValue n none j)) (old_root_relation n none i)
  rw [map_smul, term_tensor, show 4 * width n + 1 = width n + (3 * width n + 1) by omega,
    pow_add, mul_smul, smul_comm ((n + 2 : ℤ) ^ (3 * width n + 1)) (family n none).coefficient,
    smul_sub, hpair, hpair]
  rfl

theorem lower_tensor (n : ℕ) (hp : (n + 2).Prime) (r : Fin (width n)) :
    tensorEvaluation n
      ((n + 2 : ℤ) ^ (4 * width n + 1 - 2 * RootTable.depth r) •
          term n hp (some r) (some r) (some r) -
        (n + 2 : ℤ) ^ (4 * width n + 1 - RootTable.depth r) •
          (term n hp (some r) (some r) none + term n hp (some r) none (some r))) =
      twoMarked n r - (n + 2 : ℤ) ^ (width n + RootTable.depth r) • remainder n (some r) := by
  let C := family n (some r)
  have h := prime_power_bilinear_root_identity (tensorPairing n (some r))
    (n + 2) (width n) (RootTable.depth r) (RootTable.depth_le r)
    (oldValue n (some r) C.left) (oldValue n (some r) C.right)
    (oldValue n none C.left) (oldValue n none C.right)
    (alphaValue n (some r) C.left) (alphaValue n (some r) C.right)
    (alphaValue n none C.left) (alphaValue n none C.right)
    (rhoValue n r C.left) (rhoValue n r C.right)
    (old_root_relation n (some r) C.left) (old_root_relation n (some r) C.right)
    (old_root_relation n none C.left) (old_root_relation n none C.right)
    (mixed_value_relation n r C.left) (mixed_value_relation n r C.right)
  simp only [Nat.cast_add, Nat.cast_ofNat] at h
  simp only [map_sub, map_smul, map_add, term_tensor]
  calc
    _ = C.coefficient •
        ((n + 2 : ℤ) ^ (4 * width n + 1 - 2 * RootTable.depth r) •
          (tensorPairing n (some r) (oldValue n (some r) C.left) (oldValue n (some r) C.right) -
            tensorPairing n (some r) (oldValue n (some r) C.right) (oldValue n (some r) C.left)) -
          (n + 2 : ℤ) ^ (4 * width n + 1 - RootTable.depth r) •
          ((tensorPairing n (some r) (oldValue n (some r) C.left) (oldValue n none C.right) -
            tensorPairing n (some r) (oldValue n none C.right) (oldValue n (some r) C.left)) +
            (tensorPairing n (some r) (oldValue n none C.left) (oldValue n (some r) C.right) -
              tensorPairing n (some r) (oldValue n (some r) C.right) (oldValue n none C.left)))) := by
        dsimp only [C]
        module
    _ = _ := by
      rw [h]
      dsimp only [twoMarked, remainder, C]
      module

/-- The concrete witness has a tensor expression with two marked inputs in
every summand, before passing to the universal enveloping algebra. -/
theorem tensor_identity (n : ℕ) (hp : (n + 2).Prime) :
    tensorEvaluation n (freeWitness n hp) = ∑ r : Fin (width n), twoMarked n r := by
  rw [freeWitness, map_add, map_sum, top_tensor]
  simp_rw [lower_tensor]
  rw [Finset.sum_sub_distrib, ← remainders_cancel n hp]
  abel

end

end DimTor.Lie.pTor.Witness
