import DimTor.Lie.pTor.WitnessTensor
import DimTor.Lie.pTor.TensorWitness

/-! # Dimension membership and the prime multiple of the concrete witness -/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

theorem bilinear_two_marked_filtration {L : Type*} [LieRing L]
    (n : ℕ) (f : Fin n → L) (x y : L)
    (hx : x ∈ LieModule.lowerCentralSeries ℤ L L 1)
    (hy : y ∈ LieModule.lowerCentralSeries ℤ L L 1) :
    UniversalEnvelopingAlgebra.mkAlgHom ℤ L (SymmetricTail.bilinear (n + 2) f x y) ∈
        UEA.augmentationIdeal ℤ L ^ (n + 4) ∧
      Dynkin.tensorMap (SymmetricTail.bilinear (n + 2) f x y) ∈
        LieModule.lowerCentralSeries ℤ L L (n + 3) := by
  let w : WedgeLift.Alphabet n → ℕ := WedgeLift.inputs 1 1 (fun _ => 0)
  have hf (i : WedgeLift.Alphabet n) :
      WedgeLift.inputs x y f i ∈ LieModule.lowerCentralSeries ℤ L L (w i) := by
    rcases i with _ | (_ | i)
    · exact hx
    · exact hy
    · trivial
  have hw : (∑ i : WedgeLift.Alphabet n, (w i + 1)) = n + 4 := by
    simp [w, Fintype.sum_option, WedgeLift.inputs, Nat.add_comm, Nat.add_left_comm]
  have h := primeTensorEvaluation_filtration (n + 2) (none : WedgeLift.Alphabet n)
    (WedgeLift.inputs x y f) w hf
  simpa only [SymmetricTail.bilinear_apply, hw, show n + 4 - 1 = n + 3 by omega] using h

namespace Witness

open Seed.RankThree

theorem alphaValue_mem (n : ℕ) (b : Block n) (i : Fin 3) :
    alphaValue n b i ∈ LieModule.lowerCentralSeries ℤ (Example n) (Example n) 1 :=
  CompressedPresentation.marked_mem_lowerCentralSeries (n + 2) (family n) (.inl (b, i))

theorem rhoValue_mem (n : ℕ) (r : Fin (width n)) (i : Fin 3) :
    rhoValue n r i ∈ LieModule.lowerCentralSeries ℤ (Example n) (Example n) 1 :=
  CompressedPresentation.marked_mem_lowerCentralSeries (n + 2) (family n) (.inr (r, i))

theorem twoMarked_filtration (n : ℕ) (r : Fin (width n)) :
    UniversalEnvelopingAlgebra.mkAlgHom ℤ (Example n) (twoMarked n r) ∈
        UEA.augmentationIdeal ℤ (Example n) ^ (n + 4) ∧
      Dynkin.tensorMap (twoMarked n r) ∈
        LieModule.lowerCentralSeries ℤ (Example n) (Example n) (n + 3) := by
  have h₁ := bilinear_two_marked_filtration n
    (fun i => oldValue n none (context n (some r) i)) _ _
    (rhoValue_mem n r (family n (some r)).left)
    (alphaValue_mem n (some r) (family n (some r)).right)
  have h₂ := bilinear_two_marked_filtration n
    (fun i => oldValue n none (context n (some r) i)) _ _
    (rhoValue_mem n r (family n (some r)).right)
    (alphaValue_mem n (some r) (family n (some r)).left)
  constructor
  · rw [twoMarked, map_smul, map_sub, Algebra.smul_def]
    exact (UEA.augmentationIdeal ℤ (Example n) ^ (n + 4)).mul_mem_left _
      ((UEA.augmentationIdeal ℤ (Example n) ^ (n + 4)).sub_mem h₁.1 h₂.1)
  · rw [twoMarked, map_smul, map_sub]
    exact (LieModule.lowerCentralSeries ℤ (Example n) (Example n) (n + 3)).smul_mem _
      ((LieModule.lowerCentralSeries ℤ (Example n) (Example n) (n + 3)).sub_mem h₁.2 h₂.2)

theorem tensorEvaluation_enveloping (n : ℕ) (z : FreeLieAlgebra ℤ (Letter n)) :
    UniversalEnvelopingAlgebra.mkAlgHom ℤ (Example n) (tensorEvaluation n z) =
      UniversalEnvelopingAlgebra.ι ℤ
        (CompressedPresentation.quotientMap (n + 2) (family n) z) := by
  rw [tensorEvaluation, ← associativeEval_lift, associativeEval_natural]
  change associativeEval
    (fun i => UniversalEnvelopingAlgebra.ι ℤ
      (CompressedPresentation.quotientMap (n + 2) (family n) (FreeLieAlgebra.of ℤ i)))
    (FreeLieAlgebra.lift ℤ (fun i : Letter n =>
      MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z) = _
  rw [associativeEval_ι]
  change UniversalEnvelopingAlgebra.ι ℤ
    (FreeLieAlgebra.lift ℤ (CompressedPresentation.quotientMap (n + 2) (family n) ∘ FreeLieAlgebra.of ℤ) z) = _
  rw [FreeLieAlgebra.lift_comp_of]

theorem tensorEvaluation_dynkin (n : ℕ) (hp : (n + 2).Prime) :
    Dynkin.tensorMap (tensorEvaluation n (freeWitness n hp)) = (n + 2) • element n hp := by
  rw [tensorEvaluation, ← associativeEval_lift, Dynkin.tensorMap_associativeEval,
    Dynkin.dynkin_on_homogeneous_span _ (n + 2) (freeWitness_degree n hp)]
  change (n + 2) •
    (FreeLieAlgebra.lift ℤ (CompressedPresentation.quotientMap (n + 2) (family n) ∘ FreeLieAlgebra.of ℤ)
      (freeWitness n hp)) = _
  rw [FreeLieAlgebra.lift_comp_of]
  rfl

/-- The concrete element lies in `D_(p+2)` and is killed by `p`.
Its nonvanishing is established separately in `WitnessNonzero.lean`. -/
theorem element_dimension_and_multiple (n : ℕ) (hp : (n + 2).Prime) :
    element n hp ∈ dimensionSubring ℤ (Example n) (n + 4) ∧ (n + 2) • element n hp = 0 := by
  have hI : UniversalEnvelopingAlgebra.mkAlgHom ℤ (Example n)
      (∑ r : Fin (width n), twoMarked n r) ∈ UEA.augmentationIdeal ℤ (Example n) ^ (n + 4) := by
    rw [map_sum]
    exact (UEA.augmentationIdeal ℤ (Example n) ^ (n + 4)).sum_mem
      (fun r _ => (twoMarked_filtration n r).1)
  have hL : Dynkin.tensorMap (∑ r : Fin (width n), twoMarked n r) ∈
      LieModule.lowerCentralSeries ℤ (Example n) (Example n) (n + 3) := by
    rw [map_sum]
    exact (LieModule.lowerCentralSeries ℤ (Example n) (Example n) (n + 3)).toSubmodule.sum_mem
      (fun r _ => (twoMarked_filtration n r).2)
  constructor
  · rw [mem_dimensionSubring]
    rw [← tensor_identity n hp, tensorEvaluation_enveloping] at hI
    exact hI
  · rw [← tensor_identity n hp, tensorEvaluation_dynkin, lowerCentralSeries_eq_bot] at hL
    exact hL

end Witness

end

end DimTor.Lie.pTor
