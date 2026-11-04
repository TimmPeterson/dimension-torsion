import DimTor.Lie.nTor.IntegralWitness
import DimTor.Lie.nTor.ScaledProducts

/-! # The chain relations place the witness in a higher dimension subring -/

namespace DimTor.Lie.nTor.IntegralModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters
open scoped BigOperators

theorem dimension_witness {k : ℕ} {L : Type*} [LieRing L]
    (φ : Free k →ₗ⁅ℤ⁆ L) (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hsum : ∀ a, (∑ j, c a j) = M)
    (hrel : ∀ a : Inputs k,
      φ (shifted (fun a => c a.1 a.2) a) = (k + 1 : ℤ) ^ c a.1 a.2 • φ (tupleLift a)) :
    (k + 1 : ℤ) ^ M • φ (unscaled k) ∈ dimensionSubring ℤ L (k + 1 + M) := by
  let h : Free k →ₗ⁅ℤ⁆ UEA ℤ L := (UniversalEnvelopingAlgebra.ι ℤ).comp φ
  let H := associativeEval (R := ℤ) (h ∘ old)
  let I := UEA.augmentationIdeal ℤ L
  have hentry (a : TupleRelation.Index k) (j : Fin (k + 1)) :
      (k + 1 : ℤ) ^ c a j • H (TupleRelation.tuple a j) ∈ I ^ (c a j + 1) := by
    change (k + 1 : ℤ) ^ c a j • associativeEval (h ∘ old) (endpoints k (a, j)) ∈ _
    rw [associative_tuple h (a, j)]
    change (k + 1 : ℤ) ^ c a j • UniversalEnvelopingAlgebra.ι ℤ (φ (tupleLift (a, j))) ∈ _
    rw [← map_smul, ← hrel (a, j), shifted, map_right_ad_pow]
    exact lowerCentralSeries_le_dimensionSubring ℤ L (c a j)
      (right_ad_pow_mem_lowerCentralSeries (φ (q k)) (φ (auxiliary (a, j))) (c a j))
  have hprod (a : TupleRelation.Index k) :
      (k + 1 : ℤ) ^ M • (List.ofFn (fun j => H (TupleRelation.tuple a j))).prod ∈
        I ^ (k + 1 + M) := by
    simpa only [Nat.add_comm M] using scaled_product_mem I (k + 1 : ℤ)
      (fun j => H (TupleRelation.tuple a j)) (c a) (hsum a) (hentry a)
  have he := congrArg (fun P => H P) (TupleRelation.associative_relation (R := ℤ) (k := k))
  simp only [map_sub, map_sum, map_smul, map_list_prod, List.map_ofFn] at he
  rw [associative_unscaled h] at he
  rw [mem_dimensionSubring, map_smul]
  change (k + 1 : ℤ) ^ M • h (unscaled k) ∈ I ^ (k + 1 + M)
  rw [he, smul_sub, Finset.smul_sum]
  apply Submodule.sub_mem
  · exact hprod none
  · apply Submodule.sum_mem
    intro σ _
    rw [smul_comm, Finset.smul_sum]
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_left
    apply Submodule.sum_mem
    intro i _
    exact hprod (some (σ, i))

end

end DimTor.Lie.nTor.IntegralModel
