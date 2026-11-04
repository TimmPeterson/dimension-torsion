import DimTor.Lie.pTor.HeadTail
import DimTor.Lie.pTor.PrimeLift
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The metabelian projection of the integral prime-degree lift

The first-letter projection of the lift is `(p - 2)!` times the difference
of the two distinguished first-letter monomials. All scalar cancellation
takes place in a free module over the integers.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v

variable {R : Type u} {X : Type v} [CommRing R] [DecidableEq X]

namespace HeadTail

theorem singleton_add_erase_val (s : Finset X) (i : X) (hi : i ∈ s) :
    {i} + (s.erase i).val = s.val :=
  Multiset.cons_erase hi

theorem singleton_add_erase_degree (s : Finset X) (i : X) (hi : i ∈ s) :
    Finsupp.single i 1 + (s.erase i).val.toFinsupp = s.val.toFinsupp := by
  rw [← Multiset.toFinsupp_singleton, ← Multiset.toFinsupp_add,
    singleton_add_erase_val s i hi]

theorem coeff_X_mul_squarefree_of_notMem (s : Finset X) (i : X) (hi : i ∉ s)
    (P : MvPolynomial X R) :
    (MvPolynomial.X i * P).coeff s.val.toFinsupp = 0 := by
  rw [MvPolynomial.coeff_X_mul']
  simp only [Multiset.toFinsupp_support, Finset.val_toFinset, hi, if_false]

theorem coeff_X_mul_sum_X_pow_squarefree [Fintype X] (s : Finset X) (i : X)
    (hi : i ∈ s) (n : ℕ) (hn : s.card = n + 1) :
    (MvPolynomial.X i * ((∑ j : X, MvPolynomial.X j : MvPolynomial X R)) ^ n).coeff
      s.val.toFinsupp = (n.factorial : R) := by
  rw [← singleton_add_erase_degree s i hi, MvPolynomial.coeff_X_mul]
  have hc : (s.erase i).card = n := by rw [Finset.card_erase_of_mem hi, hn]; omega
  simpa only [hc] using coeff_sum_X_pow_squarefree (R := R) (s.erase i)

theorem coeff_symmetrized_commutator [Fintype X] (a i : X) (n : ℕ)
    (hcard : Fintype.card X = n + 2) :
    let U : MonoidAlgebra R (FreeMonoid X) :=
      ∑ j : X, MonoidAlgebra.single (FreeMonoid.of j) (1 : R)
    (map a (((-LieAlgebra.ad R _ U) ^ (n + 1))
      (MonoidAlgebra.single (FreeMonoid.of i) 1))).coeff
        (Finset.univ.erase a).val.toFinsupp =
      (n.factorial : R) * ((if a = i then (n + 2 : R) else 0) - 1) := by
  intro U
  rw [map_symmetrized_commutator]
  let s : Finset X := Finset.univ.erase a
  have hsc : s.card = n + 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
    omega
  change (((if a = i then ∑ j : X, MvPolynomial.X j else 0) - MvPolynomial.X i) *
    (∑ j : X, MvPolynomial.X j) ^ n : MvPolynomial X R).coeff s.val.toFinsupp = _
  by_cases hai : a = i
  · subst i
    rw [if_pos rfl, sub_mul, MvPolynomial.coeff_sub, ← pow_succ',
      coeff_X_mul_squarefree_of_notMem s a (Finset.notMem_erase a Finset.univ)]
    rw [← hsc, coeff_sum_X_pow_squarefree, hsc]
    simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      sub_zero]
    ring
  · rw [if_neg hai, zero_sub, neg_mul, MvPolynomial.coeff_neg]
    have hi : i ∈ s := by simp [s, Ne.symm hai]
    rw [coeff_X_mul_sum_X_pow_squarefree s i hi n hsc, if_neg hai]
    ring

theorem map_multilinear_symmetrized_commutator [Fintype X] (a i : X) (n : ℕ)
    (hcard : Fintype.card X = n + 2) :
    let U : MonoidAlgebra R (FreeMonoid X) :=
      ∑ j : X, MonoidAlgebra.single (FreeMonoid.of j) (1 : R)
    map a (Dynkin.multidegreePart Finset.univ.val
      (((-LieAlgebra.ad R _ U) ^ (n + 1)) (MonoidAlgebra.single (FreeMonoid.of i) 1))) =
      MvPolynomial.monomial (Finset.univ.erase a).val.toFinsupp
        ((n.factorial : R) * ((if a = i then (n + 2 : R) else 0) - 1)) := by
  intro U
  rw [← singleton_add_erase_val Finset.univ a (Finset.mem_univ a),
    map_multidegreePart, coeff_symmetrized_commutator a i n hcard]

end HeadTail

/-- The integral lift has the expected metabelian image, including the exact
factorial scalar. The assertion applies to any alphabet of cardinality `p`. -/
theorem prime_symmetrized_lie_lift_with_projection [Fintype X] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card X = p) (a b : X) :
    let U : MonoidAlgebra ℤ (FreeMonoid X) :=
      ∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
    let ι := FreeLieAlgebra.lift ℤ
      (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
    ∃ z : FreeLieAlgebra ℤ X,
      z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
        {t | Dynkin.weight (fun i : X => ({i} : Multiset X)) t = Finset.univ.val}) ∧
      (p : ℤ) • ι z = Dynkin.multidegreePart Finset.univ.val
        (((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of a) 1) -
          ((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of b) 1)) ∧
      ∀ c : X, HeadTail.map c (ι z) =
        MvPolynomial.monomial (Finset.univ.erase c).val.toFinsupp
          (((p - 2).factorial : ℤ) *
            ((if c = a then 1 else 0) - (if c = b then 1 else 0))) := by
  intro U ι
  have hcount (i : X) : Finset.univ.val.count i = 1 :=
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)
  obtain ⟨z, hzDegree, hz⟩ :=
    prime_symmetrized_lie_lift hp a b Finset.univ.val (hcount a) (hcount b)
  refine ⟨z, hzDegree, hz, ?_⟩
  intro c
  apply smul_right_injective (M := MvPolynomial X ℤ)
    (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  dsimp only
  rw [← map_smul]
  change HeadTail.map c ((p : ℤ) • ι z) = _
  rw [hz, map_sub, map_sub]
  have hp2 := hp.two_le
  have hn : p - 2 + 1 = p - 1 := by omega
  have hn' : p - 2 + 2 = p := Nat.sub_add_cancel hp.two_le
  have hq (i : X) := HeadTail.map_multilinear_symmetrized_commutator
    (R := ℤ) c i (p - 2) (hcard.trans hn'.symm)
  dsimp only at hq
  rw [hn] at hq
  rw [hq a, hq b, ← map_sub, ← map_smul]
  congr 1
  have hpcast : ((p - 2 : ℕ) : ℤ) + 2 = (p : ℤ) := by exact_mod_cast hn'
  rw [hpcast]
  simp only [smul_eq_mul]
  split_ifs <;> ring

end

end DimTor.Lie.pTor
