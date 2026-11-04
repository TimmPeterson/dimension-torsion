import DimTor.Lie.pTor.Multidegree
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Finsupp.Multiset

/-!
# First-letter coefficients with a symmetric tail

This is the associative projection used to detect the metabelian image of
the universal integral Lie lift.
-/

namespace DimTor.Lie.pTor.HeadTail

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v

variable {R : Type u} {X : Type v} [CommRing R]

/-- The commutative image of an associative polynomial. -/
def symmetrize : MonoidAlgebra R (FreeMonoid X) →ₐ[R] MvPolynomial X R :=
  MonoidAlgebra.lift R _ _ (FreeMonoid.lift MvPolynomial.X)

@[simp]
theorem symmetrize_single (xs : FreeMonoid X) (r : R) :
    symmetrize (MonoidAlgebra.single xs r) =
      r • (xs.toList.map (MvPolynomial.X : X → MvPolynomial X R)).prod := by
  rw [symmetrize, MonoidAlgebra.lift_single]
  exact congrArg (fun z => r • z) (FreeMonoid.lift_ofList _ xs.toList)

variable [DecidableEq X]

/-- Retain a chosen first letter and make the remaining letters commute. -/
def word (a : X) : List X → MvPolynomial X R
  | [] => 0
  | i :: xs => if a = i then (xs.map MvPolynomial.X).prod else 0

def map (a : X) : MonoidAlgebra R (FreeMonoid X) →ₗ[R] MvPolynomial X R :=
  Finsupp.linearCombination R (fun xs => word a xs.toList)

@[simp]
theorem map_single (a : X) (xs : FreeMonoid X) (r : R) :
    map a (Finsupp.single xs r) = r • word (R := R) a xs.toList :=
  Finsupp.linearCombination_single _ _ _

@[simp]
theorem map_generator (a i : X) :
    map a (MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) =
      if a = i then (1 : MvPolynomial X R) else 0 := by
  simp [map_single, word]

/-- Concatenation retains the first nonempty factor's first letter. -/
theorem map_mul (a : X) (P Q : MonoidAlgebra R (FreeMonoid X)) :
    map a (P * Q) = map a P * symmetrize Q + Dynkin.constantCoeff P • map a Q := by
  classical
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' ih ih' => simp [add_mul, ih, ih', add_smul]; ring
  | single xs r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add Q Q' ih ih' => simp [mul_add, ih, ih', smul_add]; ring
    | single ys s =>
      simp only [MonoidAlgebra.single_mul_single, map_single, symmetrize_single,
        Dynkin.constantCoeff_single]
      cases xs using FreeMonoid.casesOn with
      | h0 => simp [word, mul_smul]
      | ih i xs =>
        have hne : FreeMonoid.of i * xs ≠ 1 := by
          intro h
          have := congrArg FreeMonoid.toList h
          simp at this
        simp only [hne, ite_false, zero_smul, add_zero, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, List.cons_append, List.nil_append, word,
          List.map_append, List.prod_append]
        split_ifs <;> simp [Algebra.smul_def]
        ring

omit [DecidableEq X] in
theorem symmetrize_lie (P Q : MonoidAlgebra R (FreeMonoid X)) :
    symmetrize ⁅P, Q⁆ = 0 := by
  simp [LieRing.of_associative_ring_bracket, mul_comm]

theorem map_lie (a : X) {P Q : MonoidAlgebra R (FreeMonoid X)}
    (hP : Dynkin.constantCoeff P = 0) (hQ : Dynkin.constantCoeff Q = 0) :
    map a ⁅P, Q⁆ = map a P * symmetrize Q - map a Q * symmetrize P := by
  rw [LieRing.of_associative_ring_bracket, _root_.map_sub, map_mul, map_mul,
    hP, hQ, zero_smul, zero_smul, add_zero, add_zero]

omit [DecidableEq X] in
theorem constantCoeff_lie (P Q : MonoidAlgebra R (FreeMonoid X)) :
    Dynkin.constantCoeff ⁅P, Q⁆ = 0 := by
  simp [LieRing.of_associative_ring_bracket, Dynkin.constantCoeff_mul, mul_comm]

omit [DecidableEq X] in
theorem right_ad_pow_succ (U P : MonoidAlgebra R (FreeMonoid X)) (n : ℕ) :
    ((-LieAlgebra.ad R _ U) ^ (n + 1)) P = ⁅((-LieAlgebra.ad R _ U) ^ n) P, U⁆ := by
  rw [pow_succ', Module.End.mul_apply]
  change -⁅U, ((-LieAlgebra.ad R _ U) ^ n) P⁆ = _
  rw [lie_skew]

/-- After the first commutator, every right bracket multiplies the symmetric tail. -/
theorem map_right_ad_pow (a : X) {U P : MonoidAlgebra R (FreeMonoid X)}
    (hU : Dynkin.constantCoeff U = 0) (hP : Dynkin.constantCoeff P = 0) (n : ℕ) :
    map a (((-LieAlgebra.ad R _ U) ^ (n + 1)) P) =
      (map a P * symmetrize U - map a U * symmetrize P) * symmetrize U ^ n := by
  induction n with
  | zero => simp only [right_ad_pow_succ, pow_zero, Module.End.one_apply,
      map_lie a hP hU, mul_one]
  | succ n ih =>
    rw [right_ad_pow_succ, map_lie a (by rw [right_ad_pow_succ]; exact constantCoeff_lie _ _) hU,
      ih, right_ad_pow_succ, symmetrize_lie, mul_zero, sub_zero, pow_succ]
    ring

@[simp]
theorem map_sum_generators [Fintype X] (a : X) :
    map a (∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) = 1 := by
  simp [word]

theorem map_symmetrized_commutator [Fintype X] (a i : X) (n : ℕ) :
    let U : MonoidAlgebra R (FreeMonoid X) :=
      ∑ j : X, MonoidAlgebra.single (FreeMonoid.of j) (1 : R)
    let S : MvPolynomial X R := ∑ j : X, MvPolynomial.X j
    map a (((-LieAlgebra.ad R _ U) ^ (n + 1))
      (MonoidAlgebra.single (FreeMonoid.of i) 1)) =
      ((if a = i then S else 0) - MvPolynomial.X i) * S ^ n := by
  intro U S
  have hgen (j : X) :
      Dynkin.constantCoeff (MonoidAlgebra.single (FreeMonoid.of j) (1 : R)) = 0 :=
    Dynkin.constantCoeff_expand (FreeMagma.of j)
  have hU : Dynkin.constantCoeff U = 0 := by simp only [U, map_sum, hgen, Finset.sum_const_zero]
  rw [map_right_ad_pow a hU (hgen i),
    map_generator, map_sum_generators]
  have hs : symmetrize U = S := by simp [U, S]
  rw [hs]
  simp only [symmetrize_single, FreeMonoid.toList_of, List.map_singleton,
    List.prod_singleton, one_smul, one_mul, ite_mul, one_mul, zero_mul]

theorem prod_X_eq_monomial (xs : List X) :
    (xs.map (MvPolynomial.X : X → MvPolynomial X R)).prod =
      MvPolynomial.monomial (xs : Multiset X).toFinsupp 1 := by
  induction xs with
  | nil => simp [Multiset.toFinsupp_zero]
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [show (i :: xs : List X) = [i] ++ xs from rfl, ← Multiset.coe_add,
      Multiset.toFinsupp_add, Multiset.coe_singleton, Multiset.toFinsupp_singleton]
    simpa only [mul_one] using
      (MvPolynomial.monomial_mul (R := R) (s := Finsupp.single i 1)
        (s' := (xs : Multiset X).toFinsupp) (a := 1) (b := 1))

/-- Selecting a total multidegree selects the corresponding monomial in the tail. -/
theorem map_multidegreePart (a : X) (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X)) :
    map a (Dynkin.multidegreePart ({a} + d) P) =
      MvPolynomial.monomial d.toFinsupp ((map a P).coeff d.toFinsupp) := by
  classical
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [_root_.map_add, ih, ih', MvPolynomial.coeff_add]
  | single xs r =>
    rw [Dynkin.multidegreePart_single]
    cases xs using FreeMonoid.casesOn with
    | h0 => split_ifs <;> simp [word]
    | ih i xs =>
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append]
      by_cases hai : a = i
      · subst i
        have hdegree : ((a :: xs.toList : List X) : Multiset X) = {a} + d ↔
            (xs.toList : Multiset X) = d := by
          change a ::ₘ (xs.toList : Multiset X) = a ::ₘ d ↔ _
          exact Multiset.cons_inj_right a
        simp only [hdegree]
        by_cases hd : (xs.toList : Multiset X) = d
        · simp [hd, word, prod_X_eq_monomial, ← _root_.map_smul]
        · have hd' : (xs.toList : Multiset X).toFinsupp ≠ d.toFinsupp :=
            fun h => hd (Multiset.toFinsupp.injective h)
          simp [hd, word, prod_X_eq_monomial, MvPolynomial.coeff_monomial, hd']
      · split_ifs <;> simp [word, hai]

/-- Every squarefree monomial in a power of the sum of the variables has the
factorial coefficient predicted by polarization. -/
theorem coeff_sum_X_pow_squarefree [Fintype X] (s : Finset X) :
    (((∑ i : X, MvPolynomial.X i : MvPolynomial X R)) ^ s.card).coeff
      s.val.toFinsupp = (s.card.factorial : R) := by
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype,
    show s.val.toFinsupp.sum (fun _ m => m) = s.card from Multiset.toFinsupp_sum_eq s.val,
    if_pos rfl]
  congr 1
  rw [Finsupp.multinomial, Multiset.toFinsupp_sum_eq]
  have hprod : s.val.toFinsupp.prod (fun _ n => n.factorial) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi
    rw [Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem s.nodup hi]
    rfl
  rw [hprod, Nat.div_one]
  rfl

end

end DimTor.Lie.pTor.HeadTail
