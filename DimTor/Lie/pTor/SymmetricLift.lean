import DimTor.Lie.pTor.PolarizedProjection
import DimTor.Lie.pTor.Substitution

/-!
# A symmetric integral tensor polynomial whose differences are Lie polynomials

The distinguished-letter polynomial is symmetric in all the other letters.
Its difference for two choices of distinguished letter has a homogeneous free
Lie lift with the required metabelian image.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v

variable {X : Type u} [DecidableEq X] [Fintype X]

/-- The integral divided difference between a symmetrized commutator and the
unsigned polarized power. Its integrality is proved below for prime `p`. -/
def primeTensor (p : ℕ) (a : X) : MonoidAlgebra ℤ (FreeMonoid X) :=
  let U : MonoidAlgebra ℤ (FreeMonoid X) :=
    ∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
  (Dynkin.multidegreePart Finset.univ.val
    (((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of a) 1) - U ^ p)).mapRange
      (fun c => c / (p : ℤ)) (Int.zero_ediv _)

theorem primeTensor_smul {p : ℕ} (hp : p.Prime) (a : X) :
    let U : MonoidAlgebra ℤ (FreeMonoid X) :=
      ∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
    (p : ℤ) • primeTensor p a = Dynkin.multidegreePart Finset.univ.val
      (((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of a) 1) - U ^ p) := by
  intro U
  obtain ⟨Q, _, hQ⟩ := prime_symmetrized_tensor_quotient hp a Finset.univ.val
    (Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a))
  ext xs
  change (p : ℤ) * (_ / (p : ℤ)) = _
  apply Int.mul_ediv_cancel'
  refine ⟨Q xs, ?_⟩
  exact (congrArg (fun P : MonoidAlgebra ℤ (FreeMonoid X) => P xs) hQ).symm

omit [DecidableEq X] in
theorem primeTensor_support (p : ℕ) (a : X) (xs : FreeMonoid X)
    (hxs : xs ∈ (primeTensor p a).support) :
    (xs.toList : Multiset X) = Finset.univ.val :=
  Dynkin.multiset_of_mem_multidegreePart_support _ _ xs
    (Finsupp.support_mapRange (hf := Int.zero_ediv (p : ℤ)) hxs)

/-- Relabeling all letters relabels the distinguished letter as well. In
particular, permutations fixing that letter leave the polynomial unchanged. -/
theorem primeTensor_rename {Y : Type v} [DecidableEq Y] [Fintype Y]
    {p : ℕ} (hp : p.Prime) (e : X ≃ Y) (a : X) :
    associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (e i)) (1 : ℤ))
      (primeTensor p a) = primeTensor p (e a) := by
  apply smul_right_injective (M := MonoidAlgebra ℤ (FreeMonoid Y))
    (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  dsimp only
  rw [← map_smul, primeTensor_smul hp, primeTensor_smul hp,
    associativeEval_generators_multidegree e e.injective, Multiset.map_univ_val_equiv]
  congr 1
  rw [map_sub, map_right_ad_pow, map_pow, associativeEval_sum_generators,
    associativeEval_generators_single, FreeMonoid.map_of]

theorem primeTensor_eval_permutation {A : Type*} [Ring A]
    {p : ℕ} (hp : p.Prime) (e : X ≃ X) (a : X) (f : X → A) :
    associativeEval (f ∘ e) (primeTensor p a) =
      associativeEval f (primeTensor p (e a)) := by
  rw [← associativeEval_substitute_generators, primeTensor_rename hp]

/-- The symmetric tensor family supplies the precise Lie polynomial used for
each wedge term in the finite construction. -/
theorem exists_primeTensor_difference_lift {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card X = p) (a b : X) :
    let ι := FreeLieAlgebra.lift ℤ
      (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
    ∃ z : FreeLieAlgebra ℤ X,
      z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
        {t | Dynkin.weight (fun i : X => ({i} : Multiset X)) t = Finset.univ.val}) ∧
      ι z = primeTensor p a - primeTensor p b ∧
      ∀ c : X, HeadTail.map c (ι z) =
        MvPolynomial.monomial (Finset.univ.erase c).val.toFinsupp
          (((p - 2).factorial : ℤ) *
            ((if c = a then 1 else 0) - (if c = b then 1 else 0))) := by
  intro ι
  obtain ⟨z, hzDegree, hz, hq⟩ := prime_symmetrized_lie_lift_with_projection hp hcard a b
  refine ⟨z, hzDegree, ?_, hq⟩
  apply smul_right_injective (M := MonoidAlgebra ℤ (FreeMonoid X))
    (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  dsimp only
  rw [hz, smul_sub, primeTensor_smul hp, primeTensor_smul hp, map_sub, map_sub, map_sub]
  abel

end

end DimTor.Lie.pTor
