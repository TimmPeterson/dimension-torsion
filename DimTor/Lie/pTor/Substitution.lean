import DimTor.Lie.pTor.FilteredWords
import DimTor.Lie.pTor.HeadTail
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Substitution of letters in the universal Lie lift and its symmetric-tail image -/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v w

variable {R : Type u} {X : Type v} {Y : Type w} [CommRing R]

theorem prod_single_generators (σ : X → Y) (xs : List X) :
    (xs.map (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R))).prod =
      MonoidAlgebra.single (FreeMonoid.ofList (xs.map σ)) (1 : R) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, MonoidAlgebra.single_mul_single, one_mul]
    rfl

theorem associativeEval_generators_single (σ : X → Y) (xs : FreeMonoid X) (r : R) :
    associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R))
      (MonoidAlgebra.single xs r) = MonoidAlgebra.single (FreeMonoid.map σ xs) r := by
  rw [associativeEval_single, prod_single_generators]
  simp only [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

theorem associativeEval_substitute_generators {A : Type*} [Ring A] [Algebra R A]
    (f : Y → A) (σ : X → Y) (P : MonoidAlgebra R (FreeMonoid X)) :
    associativeEval f (associativeEval
      (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R)) P) =
        associativeEval (f ∘ σ) P := by
  rw [associativeEval_natural]
  have h : (associativeEval f) ∘
      (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R)) = f ∘ σ := by
    funext i
    simp
  rw [h]

theorem associativeEval_generators_multidegree [DecidableEq X] [DecidableEq Y]
    (σ : X → Y) (hσ : Function.Injective σ) (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X)) :
    associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R))
      (Dynkin.multidegreePart d P) =
    Dynkin.multidegreePart (d.map σ)
      (associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R)) P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih']
  | single xs r =>
    simp only [Dynkin.multidegreePart_single, apply_ite, map_zero,
      associativeEval_generators_single, FreeMonoid.toList_map, ← Multiset.map_coe,
      Multiset.map_eq_map hσ]
    split_ifs <;> rfl

theorem associativeEval_sum_generators [Fintype X] [Fintype Y] (e : X ≃ Y) :
    associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (e i)) (1 : R))
      (∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) =
        ∑ j : Y, MonoidAlgebra.single (FreeMonoid.of j) (1 : R) := by
  simp only [map_sum, associativeEval_generators_single, FreeMonoid.map_of]
  exact e.sum_comp (fun j =>
    (MonoidAlgebra.single (FreeMonoid.of j) (1 : R) : MonoidAlgebra R (FreeMonoid Y)))

theorem map_right_ad_pow {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (h : A →ₐ[R] B) (x y : A) (n : ℕ) :
    h (((-LieAlgebra.ad R A x) ^ n) y) =
      ((-LieAlgebra.ad R B (h x)) ^ n) (h y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    change h (-⁅x, ((-LieAlgebra.ad R A x) ^ n) y⁆) =
      -⁅h x, ((-LieAlgebra.ad R B (h x)) ^ n) (h y)⁆
    rw [map_neg, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, ih]
    rfl

namespace HeadTail

variable [DecidableEq X] [DecidableEq Y] [Fintype X]

theorem word_rename (σ : X → Y) (a : Y) (xs : List X) :
    word (R := R) a (xs.map σ) =
      ∑ i : X, if σ i = a then MvPolynomial.rename σ (word (R := R) i xs) else 0 := by
  cases xs with
  | nil => simp [word]
  | cons i xs =>
    rw [Finset.sum_eq_single i]
    · simp [word, map_list_prod, List.map_map, Function.comp_def, eq_comm]
    · intro j _ hji
      simp [word, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

/-- Substitution may identify different letters. Their first-letter components
then add, while the symmetric tails are renamed as ordinary polynomials. -/
theorem map_rename (σ : X → Y) (a : Y) (P : MonoidAlgebra R (FreeMonoid X)) :
    map a (associativeEval
      (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R)) P) =
      ∑ i : X, if σ i = a then MvPolynomial.rename σ (map i P) else 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' =>
    simp only [_root_.map_add, ih, ih']
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  | single xs r =>
    rw [associativeEval_generators_single]
    simp only [map_single, FreeMonoid.toList_map, word_rename, Finset.smul_sum,
      _root_.map_smul, smul_ite, smul_zero]

end HeadTail

namespace Dynkin

theorem length_map (σ : X → Y) (t : FreeMagma X) :
    (FreeMagma.map σ t).length = t.length := by
  induction t using FreeMagma.rec with
  | of i => rfl
  | mul s t ih ih' => exact congrArg₂ (· + ·) ih ih'

theorem eval_map {L : Type*} [LieRing L] [LieAlgebra R L]
    (f : Y → L) (σ : X → Y) (t : FreeMagma X) :
    eval f (FreeMagma.map σ t) = eval (f ∘ σ) t := by
  induction t using FreeMagma.rec with
  | of i => rfl
  | mul s t ih ih' => exact congrArg₂ (fun x y => ⁅x, y⁆) ih ih'

/-- Identifying letters preserves the total degree of the free Lie polynomial. -/
theorem rename_mem_homogeneous_span (σ : X → Y) (n : ℕ) {z : FreeLieAlgebra R X}
    (hz : z ∈ Submodule.span R
      (eval (FreeLieAlgebra.of R) '' {t : FreeMagma X | t.length = n})) :
    FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ σ) z ∈ Submodule.span R
      (eval (FreeLieAlgebra.of R) '' {t : FreeMagma Y | t.length = n}) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    rw [lift_eval, ← eval_map (R := R)]
    exact Submodule.subset_span ⟨FreeMagma.map σ t, (length_map σ t).trans ht, rfl⟩
  | zero => simp
  | add z z' _ _ ih ih' =>
    rw [map_add]
    exact Submodule.add_mem _ ih ih'
  | smul r z _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

end Dynkin

end

end DimTor.Lie.pTor
