import DimTor.Lie.pTor.MultilinearEvaluation

/-! # Filtration bounds for products of scaled inputs -/

namespace DimTor.Lie.nTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor
open scoped BigOperators

theorem scaled_product_mem {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n M : ℕ} (I : Ideal A) [I.IsTwoSided] (a : R) (f : Fin n → A) (c : Fin n → ℕ)
    (hc : (∑ j, c j) = M) (hf : ∀ j, a ^ c j • f j ∈ I ^ (c j + 1)) :
    a ^ M • (List.ofFn f).prod ∈ I ^ (M + n) := by
  have he := (MultilinearMap.mkPiAlgebraFin R n A).map_smul_univ (fun j => a ^ c j) f
  simp only [MultilinearMap.mkPiAlgebraFin_apply, Finset.prod_pow_eq_pow_sum, hc] at he
  rw [← he]
  have hm := product_mem_ideal_pow I (fun j => a ^ c j • f j) (fun j => c j + 1) hf
    (List.finRange n)
  simpa only [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hc] using hm

theorem right_ad_pow_mem_lowerCentralSeries {L : Type*} [LieRing L] (x y : L) (r : ℕ) :
    ((-LieAlgebra.ad ℤ L x) ^ r) y ∈ LieModule.lowerCentralSeries ℤ L L r := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, LieModule.lowerCentralSeries_succ]
    change -⁅x, ((-LieAlgebra.ad ℤ L x) ^ r) y⁆ ∈ _
    exact Submodule.neg_mem _ (LieSubmodule.lie_mem_lie (show x ∈ (⊤ : LieIdeal ℤ L) from trivial) ih)

end

end DimTor.Lie.nTor
