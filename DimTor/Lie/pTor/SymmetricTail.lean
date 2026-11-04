import DimTor.Lie.pTor.WedgeLift
import Mathlib.Logic.Equiv.Basic

/-!
# Symmetric tails of the integral tensor polynomial

Equal finite multisets of tail labels give equal evaluations. The proof
constructs a bijection of the indexing sets by matching their finite fibers.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v w

theorem exists_equiv_of_multiset_map_eq {I : Type u} {J : Type v} {X : Type w}
    [Fintype I] [Fintype J] (f : I → X) (g : J → X)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : I ≃ J, g ∘ e = f := by
  classical
  have hc (x : X) : Fintype.card {i : I // f i = x} = Fintype.card {j : J // g j = x} := by
    have hh := congrArg (Multiset.count x) h
    simpa only [Multiset.count_map, Fintype.card_subtype, Finset.card_def,
      Finset.filter_val, eq_comm] using hh
  let e (x : X) : {i : I // f i = x} ≃ {j : J // g j = x} := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem primeTensorEvaluation_equiv {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    {M : Type w} [AddCommGroup M] {p : ℕ} (hp : p.Prime)
    (e : I ≃ J) (a : I) (f : J → M) :
    primeTensorEvaluation p a (f ∘ e) = primeTensorEvaluation p (e a) f := by
  classical
  simp only [primeTensorEvaluation_apply]
  change associativeEval ((fun j => TensorAlgebra.ι ℤ (f j)) ∘ e) (primeTensor p a) = _
  rw [← associativeEval_substitute_generators (fun j => TensorAlgebra.ι ℤ (f j)) e (primeTensor p a),
    primeTensor_rename hp]

namespace SymmetricTail

variable {I : Type u} [Fintype I] {M : Type v} [AddCommGroup M]

def evaluation (p : ℕ) (x : M) (f : I → M) : TensorAlgebra ℤ M :=
  primeTensorEvaluation p (none : Option I) (Option.elim' x f)

theorem evaluation_eq_of_multiset_eq {J : Type w} [Fintype J]
    {p : ℕ} (hp : p.Prime) (x : M) (f : I → M) (g : J → M)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    evaluation p x f = evaluation p x g := by
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq f g h
  have he' : Option.elim' x g ∘ e.optionCongr = Option.elim' x f := by
    funext i
    cases i with
    | none => rfl
    | some i => exact congrFun he i
  have ht := primeTensorEvaluation_equiv hp e.optionCongr none (Option.elim' x g)
  rw [he'] at ht
  exact ht

def linear (p : ℕ) (f : I → M) : M →ₗ[ℤ] TensorAlgebra ℤ M := by
  classical
  exact (primeTensorEvaluation p (none : Option I)).toLinearMap (Option.elim' 0 f) none

@[simp]
theorem linear_apply (p : ℕ) (f : I → M) (x : M) : linear p f x = evaluation p x f := by
  classical
  change primeTensorEvaluation p none (Function.update (Option.elim' 0 f) none x) = _
  congr 1
  funext i
  cases i <;> simp

theorem prod_X (X : Type*) [DecidableEq X] (f : I → X) :
    (∏ i : I, MvPolynomial.X (f i)) =
      MvPolynomial.monomial (Finset.univ.val.map f).toFinsupp (1 : ℤ) := by
  have h := HeadTail.prod_X_eq_monomial (R := ℤ) (Finset.univ.val.map f).toList
  simpa only [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Multiset.map_map] using h

theorem evaluation_labels_eq {J : Type w} [Fintype J] {X : Type*} [DecidableEq X]
    {p : ℕ} (hp : p.Prime) (x : M) (v : X → M) (f : I → X) (g : J → X)
    (h : (∏ i : I, MvPolynomial.X (f i)) = (∏ j : J, (MvPolynomial.X (g j) : MvPolynomial X ℤ))) :
    evaluation p x (v ∘ f) = evaluation p x (v ∘ g) := by
  rw [prod_X, prod_X] at h
  have he := Multiset.toFinsupp.injective (MvPolynomial.monomial_left_injective (by norm_num) h)
  apply evaluation_eq_of_multiset_eq hp
  rw [← Multiset.map_map, ← Multiset.map_map, he]

variable {X : Type w} [DecidableEq X]

/-- The symmetric tensor evaluation on a single context monomial. -/
def monomialLinear (p : ℕ) (v : X → M) (d : X →₀ ℕ) : M →ₗ[ℤ] TensorAlgebra ℤ M :=
  if hd : d.sum (fun _ m => m) = p - 1 then
    linear p (v ∘ Classical.choose (WedgeLift.exists_context_enumeration d (p - 1) hd))
  else 0

theorem monomialLinear_apply {p : ℕ} (hp : p.Prime) (v : X → M) (d : X →₀ ℕ)
    (f : I → X) (hcard : Fintype.card I = p - 1)
    (hf : (∏ i : I, MvPolynomial.X (f i)) = MvPolynomial.monomial d (1 : ℤ)) (x : M) :
    monomialLinear p v d x = evaluation p x (v ∘ f) := by
  have he : (Finset.univ.val.map f).toFinsupp = d :=
    MvPolynomial.monomial_left_injective (by norm_num) ((prod_X X f).symm.trans hf)
  have hd : d.sum (fun _ m => m) = p - 1 := by
    rw [← he]
    change (Finset.univ.val.map f).toFinsupp.sum (fun _ => id) = p - 1
    rw [Multiset.toFinsupp_sum_eq, Multiset.card_map]
    exact hcard
  rw [monomialLinear, dif_pos hd, linear_apply]
  apply evaluation_labels_eq hp
  exact (Classical.choose_spec (WedgeLift.exists_context_enumeration d (p - 1) hd)).trans hf.symm

/-- Linear extension in the symmetric context polynomial. -/
def polynomialLinear (p : ℕ) (v : X → M) :
    MvPolynomial X ℤ →ₗ[ℤ] (M →ₗ[ℤ] TensorAlgebra ℤ M) :=
  Finsupp.linearCombination ℤ (monomialLinear p v)

@[simp]
theorem polynomialLinear_monomial (p : ℕ) (v : X → M) (d : X →₀ ℕ) (r : ℤ) :
    polynomialLinear p v (MvPolynomial.monomial d r) = r • monomialLinear p v d :=
  Finsupp.linearCombination_single _ _ _

theorem polynomialLinear_prod {p : ℕ} (hp : p.Prime) (v : X → M) (f : I → X)
    (hcard : Fintype.card I = p - 1) (x : M) :
    polynomialLinear p v (∏ i : I, MvPolynomial.X (f i)) x = evaluation p x (v ∘ f) := by
  rw [prod_X, polynomialLinear_monomial, one_smul]
  exact monomialLinear_apply hp v _ f hcard (prod_X X f) x

omit [DecidableEq X] [AddCommGroup M] in
theorem update_inputs_first {n : ℕ} (x y z : M) (f : Fin n → M) :
    Function.update (WedgeLift.inputs x y f) none z = WedgeLift.inputs z y f := by
  funext i
  rcases i with _ | (_ | i) <;> simp [WedgeLift.inputs]

omit [DecidableEq X] [AddCommGroup M] in
theorem update_inputs_second {n : ℕ} (x y z : M) (f : Fin n → M) :
    Function.update (WedgeLift.inputs x y f) (some none) z = WedgeLift.inputs x z f := by
  funext i
  rcases i with _ | (_ | i) <;> simp [WedgeLift.inputs]

omit [DecidableEq X] [AddCommGroup M] in
theorem inputs_eq_elim {n : ℕ} (x y : M) (f : Fin n → M) :
    Option.elim' x (Option.elim' y f) = WedgeLift.inputs x y f := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

/-- Bilinear evaluation in the two bracket positions, with the remaining
inputs fixed. -/
def bilinear (p : ℕ) (f : Fin (p - 2) → M) : M →ₗ[ℤ] M →ₗ[ℤ] TensorAlgebra ℤ M where
  toFun x :=
    { toFun := fun y => primeTensorEvaluation p (none : WedgeLift.Alphabet (p - 2))
        (WedgeLift.inputs x y f)
      map_add' := by
        intro y z
        simpa only [update_inputs_second] using
          ((primeTensorEvaluation (C := M) p (none : WedgeLift.Alphabet (p - 2))).map_update_add
            (WedgeLift.inputs x 0 f) (some none) y z)
      map_smul' := by
        intro r y
        simpa only [update_inputs_second] using
          ((primeTensorEvaluation (C := M) p (none : WedgeLift.Alphabet (p - 2))).map_update_smul
            (WedgeLift.inputs x 0 f) (some none) r y) }
  map_add' := by
    intro x y
    ext z
    simpa only [update_inputs_first] using
      ((primeTensorEvaluation (C := M) p (none : WedgeLift.Alphabet (p - 2))).map_update_add
        (WedgeLift.inputs 0 z f) none x y)
  map_smul' := by
    intro r x
    ext y
    simpa only [update_inputs_first] using
      ((primeTensorEvaluation (C := M) p (none : WedgeLift.Alphabet (p - 2))).map_update_smul
        (WedgeLift.inputs 0 y f) none r x)

@[simp]
theorem bilinear_apply (p : ℕ) (f : Fin (p - 2) → M) (x y : M) :
    bilinear p f x y = primeTensorEvaluation p (none : WedgeLift.Alphabet (p - 2))
      (WedgeLift.inputs x y f) := rfl

theorem polynomialLinear_X_prod {p : ℕ} (hp : p.Prime) (v : X → M)
    (j : X) (f : Fin (p - 2) → X) (x : M) :
    polynomialLinear p v (MvPolynomial.X j * ∏ i : Fin (p - 2), MvPolynomial.X (f i)) x =
      bilinear p (v ∘ f) x (v j) := by
  have hcard : Fintype.card (Option (Fin (p - 2))) = p - 1 := by
    simp only [Fintype.card_option, Fintype.card_fin]
    have h := hp.two_le
    omega
  have h := polynomialLinear_prod hp v (Option.elim' j f) hcard x
  rw [Fintype.prod_option] at h
  have hf : v ∘ Option.elim' j f = Option.elim' (v j) (v ∘ f) := by
    funext i
    cases i <;> rfl
  rw [hf] at h
  simpa only [evaluation, inputs_eq_elim, bilinear_apply] using h

omit [DecidableEq X] in
theorem evaluation_second {p : ℕ} (hp : p.Prime) (f : Fin (p - 2) → M) (x y : M) :
    primeTensorEvaluation p (some none : WedgeLift.Alphabet (p - 2)) (WedgeLift.inputs x y f) =
      bilinear p f y x := by
  let e := Equiv.swap (none : WedgeLift.Alphabet (p - 2)) (some none)
  have he : WedgeLift.inputs x y f ∘ e = WedgeLift.inputs y x f := by
    funext i
    rcases i with _ | (_ | i) <;> simp [e, WedgeLift.inputs, Equiv.swap_apply_def]
  have h := primeTensorEvaluation_permutation hp e none (WedgeLift.inputs x y f)
  rw [he] at h
  simpa only [e, Equiv.swap_apply_left, bilinear_apply] using h.symm

theorem row_pairing [Fintype X] {p : ℕ} (hp : p.Prime)
    (C : Seed.WedgePair X) (v a : X → M) (f : Fin (p - 2) → X)
    (hf : (∏ i : Fin (p - 2), MvPolynomial.X (f i)) = MvPolynomial.monomial C.context (1 : ℤ)) :
    (∑ i : X, polynomialLinear p v (C.row i) (a i)) =
      C.coefficient • (bilinear p (v ∘ f) (a C.left) (v C.right) -
        bilinear p (v ∘ f) (a C.right) (v C.left)) := by
  have hterm (i : X) : polynomialLinear p v (C.row i) (a i) = C.coefficient •
      ((if i = C.left then polynomialLinear p v
          (MvPolynomial.X C.right * MvPolynomial.monomial C.context 1) (a i) else 0) -
        (if i = C.right then polynomialLinear p v
          (MvPolynomial.X C.left * MvPolynomial.monomial C.context 1) (a i) else 0)) := by
    simp only [Seed.WedgePair.row, Pi.smul_apply, Seed.bracketRow_apply]
    rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply]
    split_ifs <;> simp only [map_zero, LinearMap.zero_apply]
  simp_rw [hterm]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← hf, polynomialLinear_X_prod hp, polynomialLinear_X_prod hp]

theorem lift_tensor {p : ℕ} (hp : p.Prime) (v : X → M)
    (x y : X) (f : Fin (p - 2) → X) :
    associativeEval (fun i => TensorAlgebra.ι ℤ (v i))
      (FreeLieAlgebra.lift ℤ (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
        (WedgeLift.lift hp x y f)) =
      bilinear p (v ∘ f) (v x) (v y) - bilinear p (v ∘ f) (v y) (v x) := by
  rw [WedgeLift.lift_associative, associativeEval_substitute_generators]
  have hf : (fun i => TensorAlgebra.ι ℤ (v i)) ∘ WedgeLift.inputs x y f =
      fun i => TensorAlgebra.ι ℤ (WedgeLift.inputs (v x) (v y) (v ∘ f) i) := by
    funext i
    rcases i with _ | (_ | i) <;> rfl
  rw [hf, map_sub]
  change primeTensorEvaluation p none (WedgeLift.inputs (v x) (v y) (v ∘ f)) -
    primeTensorEvaluation p (some none) (WedgeLift.inputs (v x) (v y) (v ∘ f)) = _
  rw [evaluation_second hp]
  rfl

end SymmetricTail

end

end DimTor.Lie.pTor
