import DimTor.Lie.pTor.Multidegree

/-!
# Counting one letter in noncommutative polynomials

The Euler operator multiplies a word by the number of occurrences of a chosen
letter. Its product rule is valid in the noncommutative free associative algebra.
-/

namespace DimTor.Lie.pTor.WordEuler

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v

variable {R : Type u} {X : Type v} [CommRing R] [DecidableEq X]

/-- The Euler operator for a single generator of the free associative algebra. -/
def map (a : X) :
    MonoidAlgebra R (FreeMonoid X) →ₗ[R] MonoidAlgebra R (FreeMonoid X) :=
  Finsupp.linearCombination R (fun xs =>
    (xs.toList.count a : R) • MonoidAlgebra.single xs (1 : R))

@[simp]
theorem map_single (a : X) (xs : FreeMonoid X) (r : R) :
    map a (MonoidAlgebra.single xs r) =
      MonoidAlgebra.single xs ((xs.toList.count a : R) * r) := by
  change (Finsupp.linearCombination R _) (Finsupp.single xs r) = _
  rw [Finsupp.linearCombination_single]
  simp [mul_comm]

theorem map_apply (a : X) (P : MonoidAlgebra R (FreeMonoid X)) (xs : FreeMonoid X) :
    map a P xs = (xs.toList.count a : R) * P xs := by
  classical
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp [ih, ih', mul_add]
  | single ys r =>
    change map a (MonoidAlgebra.single ys r) xs = _
    rw [map_single]
    by_cases h : ys = xs
    · subst ys; simp
    · simp [h]

@[simp]
theorem map_one (a : X) : map (R := R) a 1 = 0 := by
  rw [MonoidAlgebra.one_def, map_single]
  simp

/-- Counting a letter is a derivation of the associative product. -/
theorem map_mul (a : X) (P Q : MonoidAlgebra R (FreeMonoid X)) :
    map a (P * Q) = map a P * Q + P * map a Q := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' ih ih' => simp [add_mul, ih, ih']; abel
  | single xs r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add Q Q' ih ih' => simp [mul_add, ih, ih']; abel
    | single ys s =>
      change map a (MonoidAlgebra.single xs r * MonoidAlgebra.single ys s) = _
      simp only [MonoidAlgebra.single_mul_single, map_single, FreeMonoid.toList_mul,
        List.count_append, Nat.cast_add, ← MonoidAlgebra.single_add]
      congr 1
      ring

/-- The noncommutative power rule, with one distinguished factor in each position. -/
theorem map_pow (a : X) (P : MonoidAlgebra R (FreeMonoid X)) (n : ℕ) :
    map a (P ^ n) = ∑ k ∈ Finset.range n, P ^ k * map a P * P ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have h : n - 1 - k + 1 = n - k := by
      have := Finset.mem_range.mp hk
      omega
    rw [mul_assoc, ← pow_succ, h]

/-- On a fixed multidegree, the Euler operator acts by that letter's multiplicity. -/
theorem multidegreePart_map (a : X) (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X)) :
    Dynkin.multidegreePart d (map a P) = (d.count a : R) • Dynkin.multidegreePart d P := by
  classical
  ext xs
  by_cases h : (xs.toList : Multiset X) = d
  · rw [Dynkin.multidegreePart_apply_of_eq d _ xs h, map_apply,
      MonoidAlgebra.smul_apply, Dynkin.multidegreePart_apply_of_eq d _ xs h]
    have hc := congrArg (Multiset.count a) h
    simp only [Multiset.coe_count] at hc
    rw [hc]
    rfl
  · rw [Dynkin.multidegreePart_apply_of_ne d _ xs h, MonoidAlgebra.smul_apply,
      Dynkin.multidegreePart_apply_of_ne d _ xs h, smul_zero]

/-- Applying the Euler operator to the sum of all generators selects its own generator. -/
theorem map_sum_generators [Fintype X] (a : X) :
    map (R := R) a (∑ i : X, MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : R) := by
  classical
  simp [map_single, List.count_singleton, apply_ite]

end

end DimTor.Lie.pTor.WordEuler
