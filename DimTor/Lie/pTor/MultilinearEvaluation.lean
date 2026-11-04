import DimTor.Lie.pTor.SymmetricLift
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Multilinear evaluation of squarefree associative polynomials -/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v w

variable {R : Type u} {X : Type v} {A : Type w}
variable [CommRing R] [Ring A] [Algebra R A]

theorem prod_update_of_notMem [DecidableEq X] (f : X → A) (a : X) (x : A)
    (xs : List X) (ha : a ∉ xs) :
    (xs.map (Function.update f a x)).prod = (xs.map f).prod := by
  congr 1
  apply List.map_congr_left
  intro i hi
  exact Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi)) x f

theorem prod_update_add_of_count_one [DecidableEq X] (f : X → A) (a : X) (x y : A)
    (xs : List X) (ha : xs.count a = 1) :
    (xs.map (Function.update f a (x + y))).prod =
      (xs.map (Function.update f a x)).prod + (xs.map (Function.update f a y)).prod := by
  induction xs with
  | nil => simp at ha
  | cons i xs ih =>
    by_cases hai : i = a
    · subst i
      have hzero : xs.count a = 0 := by simpa using ha
      have hnot : a ∉ xs := List.count_eq_zero.mp hzero
      simp only [List.map_cons, List.prod_cons, Function.update_self]
      rw [prod_update_of_notMem f a (x + y) xs hnot,
        prod_update_of_notMem f a x xs hnot, prod_update_of_notMem f a y xs hnot, add_mul]
    · have hcount : xs.count a = 1 := by simpa [List.count_cons, hai] using ha
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hai]
      rw [ih hcount, mul_add]

theorem prod_update_smul_of_count_one [DecidableEq X] (f : X → A) (a : X) (r : R) (x : A)
    (xs : List X) (ha : xs.count a = 1) :
    (xs.map (Function.update f a (r • x))).prod =
      r • (xs.map (Function.update f a x)).prod := by
  induction xs with
  | nil => simp at ha
  | cons i xs ih =>
    by_cases hai : i = a
    · subst i
      have hzero : xs.count a = 0 := by simpa using ha
      have hnot : a ∉ xs := List.count_eq_zero.mp hzero
      simp only [List.map_cons, List.prod_cons, Function.update_self]
      rw [prod_update_of_notMem f a (r • x) xs hnot,
        prod_update_of_notMem f a x xs hnot, smul_mul_assoc]
    · have hcount : xs.count a = 1 := by simpa [List.count_cons, hai] using ha
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hai]
      rw [ih hcount, mul_smul_comm]

theorem associativeEval_eq_sum (f : X → A) (P : MonoidAlgebra R (FreeMonoid X)) :
    associativeEval f P = ∑ xs ∈ P.support, P xs • (xs.toList.map f).prod := by
  rw [associativeEval, MonoidAlgebra.lift_apply]
  apply Finset.sum_congr rfl
  intro xs _
  exact congrArg (fun z => P xs • z) (FreeMonoid.lift_ofList f xs.toList)

/-- A polynomial in which every letter occurs once evaluates multilinearly,
also when the values are in a noncommutative algebra. -/
def multilinearEval [Fintype X] (P : MonoidAlgebra R (FreeMonoid X))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset X) = Finset.univ.val) :
    MultilinearMap R (fun _ : X => A) A where
  toFun f := associativeEval f P
  map_update_add' f a x y := by
    rw [associativeEval_eq_sum, associativeEval_eq_sum, associativeEval_eq_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro xs hxs
    have ha : xs.toList.count a = 1 := by
      rw [← Multiset.coe_count]
      rw [hP xs hxs]
      exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)
    rw [prod_update_add_of_count_one f a x y xs.toList ha, smul_add]
  map_update_smul' f a r x := by
    rw [associativeEval_eq_sum, associativeEval_eq_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro xs hxs
    have ha : xs.toList.count a = 1 := by
      rw [← Multiset.coe_count]
      rw [hP xs hxs]
      exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)
    rw [prod_update_smul_of_count_one f a r x xs.toList ha]
    exact smul_comm _ _ _

@[simp]
theorem multilinearEval_apply [Fintype X] (P : MonoidAlgebra R (FreeMonoid X))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset X) = Finset.univ.val) (f : X → A) :
    multilinearEval P hP f = associativeEval f P := rfl

/-- The distinguished-letter tensor polynomial evaluated on an arbitrary
abelian group. This is the multilinear map used on the rows of the wedge boundary. -/
def primeTensorEvaluation [Fintype X] {C : Type*} [AddCommGroup C] (p : ℕ) (a : X) :
    MultilinearMap ℤ (fun _ : X => C) (TensorAlgebra ℤ C) :=
  (multilinearEval (A := TensorAlgebra ℤ C) (primeTensor p a)
    (primeTensor_support p a)).compLinearMap (fun _ => TensorAlgebra.ι ℤ)

@[simp]
theorem primeTensorEvaluation_apply [Fintype X] {C : Type*} [AddCommGroup C]
    (p : ℕ) (a : X) (f : X → C) :
    primeTensorEvaluation p a f =
      associativeEval (fun i => TensorAlgebra.ι ℤ (f i)) (primeTensor p a) := rfl

/-- The tensor evaluation is symmetric in every input except the distinguished one. -/
theorem primeTensorEvaluation_permutation [Fintype X] [DecidableEq X]
    {C : Type*} [AddCommGroup C] {p : ℕ} (hp : p.Prime)
    (e : X ≃ X) (a : X) (f : X → C) :
    primeTensorEvaluation p a (f ∘ e) = primeTensorEvaluation p (e a) f :=
  primeTensor_eval_permutation hp e a (fun i => TensorAlgebra.ι ℤ (f i))

end

end DimTor.Lie.pTor
