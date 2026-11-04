import DimTor.Lie.pTor.TensorDynkin
import DimTor.Lie.pTor.DimensionWitness
import DimTor.Lie.pTor.MultilinearEvaluation

/-!
# Turning a marked tensor identity into a dimension-factor witness

The tensor identity is taken in the tensor algebra of the additive module,
so it remembers exactly the additive relations needed by Dynkin projection.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w v'

variable {R : Type u} {X : Type v} {Y : Type v'} {L : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

open scoped BigOperators

theorem sum_weights_of_multidegree_univ [Fintype X] (w : X → ℕ) (xs : FreeMonoid X)
    (hxs : (xs.toList : Multiset X) = Finset.univ.val) :
    (xs.toList.map w).sum = ∑ i : X, w i := by
  have h := congrArg (fun d : Multiset X => (d.map w).sum) hxs
  simpa only [Multiset.map_coe, Multiset.sum_coe] using h

/-- A homogeneous Lie polynomial with a tensor expression of larger filtration
weight lies in that dimension term, and its degree multiple lies in the
corresponding lower central term. -/
theorem dimension_and_multiple_of_tensor_identity (f : X → L) (g : Y → L)
    (w : Y → ℕ) (hg : ∀ i, g i ∈ LieModule.lowerCentralSeries R L L (w i))
    (z : FreeLieAlgebra R X) (d n : ℕ)
    (hz : z ∈ Submodule.span R
      (Dynkin.eval (FreeLieAlgebra.of R) '' {t : FreeMagma X | t.length = d}))
    (P : MonoidAlgebra R (FreeMonoid Y))
    (hP : ∀ xs ∈ P.support, n ≤ (xs.toList.map (fun i => w i + 1)).sum)
    (hTensor :
      associativeEval (fun i => TensorAlgebra.ι R (f i))
        (FreeLieAlgebra.lift R (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z) =
      associativeEval (fun i => TensorAlgebra.ι R (g i)) P) :
    FreeLieAlgebra.lift R f z ∈ dimensionSubring R L n ∧
      d • FreeLieAlgebra.lift R f z ∈ LieModule.lowerCentralSeries R L L (n - 1) := by
  constructor
  · have h := congrArg (UniversalEnvelopingAlgebra.mkAlgHom R L) hTensor
    rw [associativeEval_natural, associativeEval_natural] at h
    change associativeEval (fun i => UniversalEnvelopingAlgebra.ι R (f i))
        (FreeLieAlgebra.lift R (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z) =
      associativeEval (fun i => UniversalEnvelopingAlgebra.ι R (g i)) P at h
    rw [mem_dimensionSubring, ← associativeEval_ι, h]
    exact associativeEval_mem_ideal_pow (UEA.augmentationIdeal R L)
      (fun i => UniversalEnvelopingAlgebra.ι R (g i)) (fun i => w i + 1)
      (fun i => lowerCentralSeries_le_dimensionSubring R L (w i) (hg i)) P n hP
  · have h := congrArg (Dynkin.tensorMap (R := R) (L := L)) hTensor
    rw [Dynkin.tensorMap_associativeEval, Dynkin.tensorMap_associativeEval,
      Dynkin.dynkin_on_homogeneous_span f d hz] at h
    rw [h]
    exact Dynkin.map_mem_lowerCentralSeries g w hg P n hP

/-- The symmetric tensor polynomial preserves all marked input weights.
In particular, two inputs of weight two give total weight `card X + 2`. -/
theorem primeTensorEvaluation_filtration [Fintype X] (p : ℕ) (a : X)
    (f : X → L) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries ℤ L L (w i)) :
    UniversalEnvelopingAlgebra.mkAlgHom ℤ L (primeTensorEvaluation p a f) ∈
        UEA.augmentationIdeal ℤ L ^ (∑ i : X, (w i + 1)) ∧
      Dynkin.tensorMap (primeTensorEvaluation p a f) ∈
        LieModule.lowerCentralSeries ℤ L L ((∑ i : X, (w i + 1)) - 1) := by
  have hP (xs : FreeMonoid X) (hxs : xs ∈ (primeTensor p a).support) :
      (∑ i : X, (w i + 1)) ≤ (xs.toList.map (fun i => w i + 1)).sum :=
    (sum_weights_of_multidegree_univ _ xs (primeTensor_support p a xs hxs)).ge
  constructor
  · rw [primeTensorEvaluation_apply, associativeEval_natural]
    change associativeEval (fun i => UniversalEnvelopingAlgebra.ι ℤ (f i)) (primeTensor p a) ∈ _
    exact associativeEval_mem_ideal_pow (UEA.augmentationIdeal ℤ L)
      (fun i => UniversalEnvelopingAlgebra.ι ℤ (f i)) (fun i => w i + 1)
      (fun i => lowerCentralSeries_le_dimensionSubring ℤ L (w i) (hf i)) _ _ hP
  · rw [primeTensorEvaluation_apply, Dynkin.tensorMap_associativeEval]
    exact Dynkin.map_mem_lowerCentralSeries f w hf _ _ hP

/-- The final order calculation can be made as soon as a detecting character
establishes that the tensor witness is nonzero modulo the lower central term. -/
theorem exists_prime_order_of_tensor_witness {p n : ℕ} (hp : p.Prime)
    (f : X → L) (g : Y → L) (w : Y → ℕ)
    (hg : ∀ i, g i ∈ LieModule.lowerCentralSeries ℤ L L (w i))
    (z : FreeLieAlgebra ℤ X)
    (hz : z ∈ Submodule.span ℤ
      (Dynkin.eval (FreeLieAlgebra.of ℤ) '' {t : FreeMagma X | t.length = p}))
    (P : MonoidAlgebra ℤ (FreeMonoid Y))
    (hP : ∀ xs ∈ P.support, n ≤ (xs.toList.map (fun i => w i + 1)).sum)
    (hTensor :
      associativeEval (fun i => TensorAlgebra.ι ℤ (f i))
        (FreeLieAlgebra.lift ℤ (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z) =
      associativeEval (fun i => TensorAlgebra.ι ℤ (g i)) P)
    (hne : FreeLieAlgebra.lift ℤ f z ∉ LieModule.lowerCentralSeries ℤ L L (n - 1)) :
    ∃ q : dimensionFactor ℤ L n, addOrderOf q = p := by
  obtain ⟨hD, hpz⟩ := dimension_and_multiple_of_tensor_identity f g w hg z p n hz P hP hTensor
  exact exists_prime_order_of_dimension_witness hp _ hD hpz hne

end

end DimTor.Lie.pTor
