import DimTor.Lie.pTor.Homogeneous
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Integral Lie lifts from weighted Dynkin projections

If a nonzero scalar multiple of an associative polynomial is a linear combination
of Lie words of weight one, the polynomial itself has a free Lie lift. The proof
cancels scalars only in the free associative algebra, not in the target Lie ring.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

variable {R : Type u} {X : Type v} [CommRing R] [IsDomain R]

/-- Weighted Dynkin projection recovers an integral quotient of weight-one Lie words. -/
theorem lift_dynkin_of_smul_mem_span (w : X → R) (S : Set (FreeMagma X))
    (hS : ∀ t ∈ S, Dynkin.weight w t = 1)
    (P : MonoidAlgebra R (FreeMonoid X)) {r : R} (hr : r ≠ 0)
    (hP : r • P ∈ Submodule.span R (Dynkin.expand '' S)) :
    FreeLieAlgebra.lift R (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R))
      (Dynkin.map (FreeLieAlgebra.of R) (fun i => w i • FreeLieAlgebra.of R i) P) = P := by
  let f := FreeLieAlgebra.of R (X := X)
  let h := FreeLieAlgebra.lift R (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : R))
  have hnat := Dynkin.map_natural h f (fun i => w i • f i) P
  have hf : h ∘ f = fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R) := by
    funext i
    exact FreeLieAlgebra.lift_of_apply _ _
  have hw : h ∘ (fun i => w i • f i) =
      fun i => w i • MonoidAlgebra.single (FreeMonoid.of i) (1 : R) := by
    funext i
    simp only [Function.comp_apply, map_smul]
    rw [show h (f i) = MonoidAlgebra.single (FreeMonoid.of i) (1 : R) from congrFun hf i]
  rw [hf, hw] at hnat
  change h (Dynkin.map f (fun i => w i • f i) P) = P
  rw [hnat]
  have hfix := Dynkin.weighted_dynkin_on_span w 1 S hS hP
  rw [one_smul, map_smul] at hfix
  apply smul_right_injective (M := MonoidAlgebra R (FreeMonoid X)) hr
  exact hfix

/-- A coefficientwise integral quotient of weight-one Lie words is again a Lie polynomial. -/
theorem exists_lie_lift_of_smul_mem_span (w : X → R) (S : Set (FreeMagma X))
    (hS : ∀ t ∈ S, Dynkin.weight w t = 1)
    (P : MonoidAlgebra R (FreeMonoid X)) {r : R} (hr : r ≠ 0)
    (hP : r • P ∈ Submodule.span R (Dynkin.expand '' S)) :
    ∃ z : FreeLieAlgebra R X,
      FreeLieAlgebra.lift R (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z = P :=
  ⟨_, lift_dynkin_of_smul_mem_span w S hS P hr hP⟩

/-- Coefficient divisibility gives an integral Lie quotient for weight-one polynomials. -/
theorem exists_lie_quotient_of_dvd_coeff (w : X → ℤ) (S : Set (FreeMagma X))
    (hS : ∀ t ∈ S, Dynkin.weight w t = 1)
    (P : MonoidAlgebra ℤ (FreeMonoid X))
    (hP : P ∈ Submodule.span ℤ (Dynkin.expand '' S))
    {r : ℤ} (hr : r ≠ 0) (hdiv : ∀ xs, r ∣ P xs) :
    ∃ z : FreeLieAlgebra ℤ X,
      r • FreeLieAlgebra.lift ℤ
        (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z = P := by
  let Q : MonoidAlgebra ℤ (FreeMonoid X) :=
    P.mapRange (fun a => a / r) (Int.zero_ediv r)
  have hQ : r • Q = P := by
    ext xs
    change r * (P xs / r) = P xs
    exact Int.mul_ediv_cancel' (hdiv xs)
  have hQP : r • Q ∈ Submodule.span ℤ (Dynkin.expand '' S) := by
    rw [hQ]
    exact hP
  obtain ⟨z, hz⟩ := exists_lie_lift_of_smul_mem_span w S hS Q hr hQP
  exact ⟨z, by rw [hz, hQ]⟩

/-- Integral division preserves the multidegree when one letter occurs exactly once. -/
theorem exists_homogeneous_lie_quotient_of_multidegree [DecidableEq X]
    (a : X) (d : Multiset X) (hd : d.count a = 1)
    (P : MonoidAlgebra ℤ (FreeMonoid X))
    (hLie : P ∈ Submodule.span ℤ (Set.range Dynkin.expand))
    (hDegree : ∀ xs ∈ P.support, (xs.toList : Multiset X) = d)
    {r : ℤ} (hr : r ≠ 0) (hdiv : ∀ xs, r ∣ P xs) :
    ∃ z : FreeLieAlgebra ℤ X,
      z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
        {t | Dynkin.weight (fun i : X => ({i} : Multiset X)) t = d}) ∧
      r • FreeLieAlgebra.lift ℤ
        (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z = P := by
  let S : Set (FreeMagma X) :=
    {t | Dynkin.weight (fun i : X => ({i} : Multiset X)) t = d}
  have hSpan : P ∈ Submodule.span ℤ (Dynkin.expand '' S) := by
    have h := Dynkin.multidegreePart_mem_span d Set.univ
      (by simpa only [Set.image_univ] using hLie)
    rw [Dynkin.multidegreePart_eq_self d P hDegree] at h
    simpa only [Set.mem_univ, true_and] using h
  let w : X → ℤ := fun i => if a = i then 1 else 0
  have hS : ∀ t ∈ S, Dynkin.weight w t = 1 := by
    intro t ht
    rw [Dynkin.weight_single_eq_count, ht, hd]
    rfl
  let Q : MonoidAlgebra ℤ (FreeMonoid X) :=
    P.mapRange (fun c => c / r) (Int.zero_ediv r)
  have hQ : r • Q = P := by
    ext xs
    change r * (P xs / r) = P xs
    exact Int.mul_ediv_cancel' (hdiv xs)
  have hQP : r • Q ∈ Submodule.span ℤ (Dynkin.expand '' S) := by
    rw [hQ]
    exact hSpan
  refine ⟨Dynkin.map (FreeLieAlgebra.of ℤ)
    (fun i => w i • FreeLieAlgebra.of ℤ i) Q, ?_, ?_⟩
  · apply Dynkin.map_mem_span_multidegree
    intro xs hxs
    exact hDegree xs (Finsupp.support_mapRange hxs)
  · rw [lift_dynkin_of_smul_mem_span w S hS Q hr hQP, hQ]

/-- Integral division of a Lie polynomial is possible in any multidegree in which
one specified letter occurs exactly once. -/
theorem exists_lie_quotient_of_multidegree [DecidableEq X]
    (a : X) (d : Multiset X) (hd : d.count a = 1)
    (P : MonoidAlgebra ℤ (FreeMonoid X))
    (hLie : P ∈ Submodule.span ℤ (Set.range Dynkin.expand))
    (hDegree : ∀ xs ∈ P.support, (xs.toList : Multiset X) = d)
    {r : ℤ} (hr : r ≠ 0) (hdiv : ∀ xs, r ∣ P xs) :
    ∃ z : FreeLieAlgebra ℤ X,
      r • FreeLieAlgebra.lift ℤ
        (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z = P := by
  obtain ⟨z, _, hz⟩ :=
    exists_homogeneous_lie_quotient_of_multidegree a d hd P hLie hDegree hr hdiv
  exact ⟨z, hz⟩

end

end DimTor.Lie.pTor
