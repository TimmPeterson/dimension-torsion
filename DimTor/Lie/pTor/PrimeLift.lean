import DimTor.Lie.pTor.AdjointExpansion
import DimTor.Lie.pTor.IntegralLift
import DimTor.Lie.pTor.WordEuler

/-!
# An integral lift of symmetrized prime-degree commutator differences

Polarization is implemented by selecting a multidegree. The Euler operator
identifies the unsigned terms, so the difference of two projected commutators
is divisible by the prime. Weighted Dynkin projection gives its integral Lie lift.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u

variable {X : Type u} [DecidableEq X]

/-- In multidegree containing `a` once, differentiating a power with respect to
`a` and projecting recovers the projection of that power. -/
theorem multidegreePart_sum_insert (a : X) (d : Multiset X) (hd : d.count a = 1)
    (U : MonoidAlgebra ℤ (FreeMonoid X))
    (hU : WordEuler.map a U = MonoidAlgebra.single (FreeMonoid.of a) (1 : ℤ)) (n : ℕ) :
    Dynkin.multidegreePart d
      (∑ k ∈ Finset.range n, U ^ k * MonoidAlgebra.single (FreeMonoid.of a) (1 : ℤ) *
        U ^ (n - 1 - k)) = Dynkin.multidegreePart d (U ^ n) := by
  have h := congrArg (Dynkin.multidegreePart d) (WordEuler.map_pow a U n)
  rw [WordEuler.multidegreePart_map, hd, Nat.cast_one, one_smul, hU] at h
  exact h.symm

/-- The unsigned polarized power differs from the symmetrized commutator by
an integral multiple of `p`, in the same multidegree. -/
theorem prime_symmetrized_tensor_quotient [Fintype X] {p : ℕ} (hp : p.Prime)
    (a : X) (d : Multiset X) (ha : d.count a = 1) :
    let U : MonoidAlgebra ℤ (FreeMonoid X) :=
      ∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
    ∃ Q : MonoidAlgebra ℤ (FreeMonoid X),
      (∀ xs ∈ Q.support, (xs.toList : Multiset X) = d) ∧
      (p : ℤ) • Q = Dynkin.multidegreePart d
        (((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of a) 1) -
          U ^ p) := by
  intro U
  obtain ⟨Q, hQ⟩ : ∃ Q : MonoidAlgebra ℤ (FreeMonoid X),
      ((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of a) 1) -
        ∑ k ∈ Finset.range p,
          U ^ k * MonoidAlgebra.single (FreeMonoid.of a) 1 * U ^ (p - 1 - k) =
            (p : ℤ) • Q :=
    ⟨_, prime_right_ad_sub_sum U (MonoidAlgebra.single (FreeMonoid.of a) 1) hp⟩
  refine ⟨Dynkin.multidegreePart d Q,
    Dynkin.multiset_of_mem_multidegreePart_support d Q, ?_⟩
  have h := congrArg (Dynkin.multidegreePart d) hQ
  rw [map_sub, map_smul,
    multidegreePart_sum_insert a d ha U (WordEuler.map_sum_generators a) p] at h
  simpa only [map_sub] using h.symm

/-- The universal difference of symmetrized commutators in prime degree has an
integral Lie quotient by `p`. Each distinguished letter occurs once in `d`. -/
theorem prime_symmetrized_lie_lift [Fintype X] {p : ℕ} (hp : p.Prime)
    (a b : X) (d : Multiset X) (ha : d.count a = 1) (hb : d.count b = 1) :
    let U : MonoidAlgebra ℤ (FreeMonoid X) :=
      ∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
    ∃ z : FreeLieAlgebra ℤ X,
      z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
        {t | Dynkin.weight (fun i : X => ({i} : Multiset X)) t = d}) ∧
      (p : ℤ) • FreeLieAlgebra.lift ℤ
        (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z =
      Dynkin.multidegreePart d
        (((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of a) 1) -
          ((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of b) 1)) := by
  let U : MonoidAlgebra ℤ (FreeMonoid X) :=
    ∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
  let F (i : X) :=
    ((-LieAlgebra.ad ℤ _ U) ^ (p - 1)) (MonoidAlgebra.single (FreeMonoid.of i) 1)
  have hproj (i : X) (hi : d.count i = 1) :
      ∃ Q : MonoidAlgebra ℤ (FreeMonoid X),
        Dynkin.multidegreePart d (F i) - Dynkin.multidegreePart d (U ^ p) = (p : ℤ) • Q := by
    obtain ⟨Q, _, hQ⟩ := prime_symmetrized_tensor_quotient hp i d hi
    exact ⟨Q, by simpa only [map_sub] using hQ.symm⟩
  obtain ⟨Qa, hQa⟩ := hproj a ha
  obtain ⟨Qb, hQb⟩ := hproj b hb
  let P := Dynkin.multidegreePart d (F a - F b)
  have hdiv : P = (p : ℤ) • (Qa - Qb) := by
    change Dynkin.multidegreePart d (F a - F b) = _
    rw [map_sub]
    calc
      _ = (Dynkin.multidegreePart d (F a) - Dynkin.multidegreePart d (U ^ p)) -
          (Dynkin.multidegreePart d (F b) - Dynkin.multidegreePart d (U ^ p)) := by abel
      _ = (p : ℤ) • (Qa - Qb) := by rw [hQa, hQb, smul_sub]
  have hU : U ∈ Submodule.span ℤ (Set.range Dynkin.expand) := by
    apply Submodule.sum_mem
    intro i _
    exact Dynkin.generator_mem_span_expand i
  have hF (i : X) : F i ∈ Submodule.span ℤ (Set.range Dynkin.expand) :=
    Dynkin.right_ad_pow_mem_span_expand hU (Dynkin.generator_mem_span_expand i) (p - 1)
  apply exists_homogeneous_lie_quotient_of_multidegree a d ha P
    (Dynkin.multidegreePart_mem_span_expand d (Submodule.sub_mem _ (hF a) (hF b)))
    (Dynkin.multiset_of_mem_multidegreePart_support d (F a - F b))
    (by exact_mod_cast hp.ne_zero)
  intro xs
  refine ⟨(Qa - Qb) xs, ?_⟩
  have h := congrArg (fun Q : MonoidAlgebra ℤ (FreeMonoid X) => Q xs) hdiv
  simpa only [MonoidAlgebra.smul_apply, smul_eq_mul] using h

end

end DimTor.Lie.pTor
