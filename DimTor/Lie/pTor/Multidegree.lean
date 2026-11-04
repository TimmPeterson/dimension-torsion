import DimTor.Lie.pTor.Dynkin
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Multiset.AddSub

/-! # Multidegree projections preserve integral Lie polynomials -/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

variable {R : Type u} {X : Type v} [CommRing R]

namespace Dynkin

/-- Associative expansion preserves the multiset of leaves of a Lie word. -/
theorem multiset_of_mem_expand_support (t : FreeMagma X) (xs : FreeMonoid X)
    (hxs : xs ∈ (expand (R := R) t).support) :
    (xs.toList : Multiset X) = weight (fun i : X => ({i} : Multiset X)) t := by
  classical
  induction t using FreeMagma.rec generalizing xs with
  | of i =>
    have hx : xs = FreeMonoid.of i := Finset.mem_singleton.mp
      (Finsupp.support_single_subset hxs)
    subst xs
    rfl
  | mul a b ih ih' =>
    change xs ∈ (expand (R := R) a * expand b - expand b * expand a).support at hxs
    rcases Finset.mem_union.mp (Finsupp.support_sub hxs) with h | h
    · obtain ⟨ys, hy, zs, hz, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_mul _ _ h)
      simp only [FreeMonoid.toList_mul, ← Multiset.coe_add, ih _ hy, ih' _ hz, weight]
    · obtain ⟨ys, hy, zs, hz, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_mul _ _ h)
      simp only [FreeMonoid.toList_mul, ← Multiset.coe_add, ih' _ hy, ih _ hz, weight,
        add_comm]

/-- Keep exactly the associative words with the prescribed multiset of letters. -/
def multidegreePart (d : Multiset X) :
    MonoidAlgebra R (FreeMonoid X) →ₗ[R] MonoidAlgebra R (FreeMonoid X) := by
  classical
  let S : Set (FreeMonoid X) := {xs | (xs.toList : Multiset X) = d}
  exact (Finsupp.supported R R S).subtype.comp (Finsupp.restrictDom R R S)

theorem multidegreePart_single_of_eq (d : Multiset X) (xs : FreeMonoid X) (r : R)
    (h : (xs.toList : Multiset X) = d) :
    multidegreePart d (MonoidAlgebra.single xs r) = MonoidAlgebra.single xs r := by
  classical
  exact Finsupp.filter_single_of_pos _ h

theorem multidegreePart_single_of_ne (d : Multiset X) (xs : FreeMonoid X) (r : R)
    (h : (xs.toList : Multiset X) ≠ d) :
    multidegreePart d (MonoidAlgebra.single xs r) = 0 := by
  classical
  exact Finsupp.filter_single_of_neg _ h

theorem multidegreePart_single [DecidableEq X]
    (d : Multiset X) (xs : FreeMonoid X) (r : R) :
    multidegreePart d (MonoidAlgebra.single xs r) =
      if (xs.toList : Multiset X) = d then MonoidAlgebra.single xs r else 0 := by
  split_ifs with h
  · exact multidegreePart_single_of_eq d xs r h
  · exact multidegreePart_single_of_ne d xs r h

theorem multidegreePart_apply_of_eq (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X)) (xs : FreeMonoid X)
    (h : (xs.toList : Multiset X) = d) : multidegreePart d P xs = P xs := by
  classical
  exact Finsupp.filter_apply_pos _ _ h

theorem multidegreePart_apply_of_ne (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X)) (xs : FreeMonoid X)
    (h : (xs.toList : Multiset X) ≠ d) : multidegreePart d P xs = 0 := by
  classical
  exact Finsupp.filter_apply_neg _ _ h

theorem multiset_of_mem_multidegreePart_support (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X)) (xs : FreeMonoid X)
    (hxs : xs ∈ (multidegreePart d P).support) : (xs.toList : Multiset X) = d := by
  by_contra h
  exact (Finsupp.mem_support_iff.mp hxs) (multidegreePart_apply_of_ne d P xs h)

/-- Projection fixes any polynomial supported in the requested multidegree. -/
theorem multidegreePart_eq_self (d : Multiset X) (P : MonoidAlgebra R (FreeMonoid X))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset X) = d) :
    multidegreePart d P = P := by
  classical
  ext xs
  by_cases h : (xs.toList : Multiset X) = d
  · exact multidegreePart_apply_of_eq d _ xs h
  · rw [multidegreePart_apply_of_ne d _ xs h]
    symm
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact h (hP xs hmem)

/-- Projection fixes a homogeneous Lie word of the requested multidegree. -/
theorem multidegreePart_expand_of_eq (d : Multiset X) (t : FreeMagma X)
    (ht : weight (fun i : X => ({i} : Multiset X)) t = d) :
    multidegreePart d (expand (R := R) t) = expand t :=
  multidegreePart_eq_self d _ fun xs hxs =>
    (multiset_of_mem_expand_support t xs hxs).trans ht

/-- Projection kills a homogeneous Lie word of another multidegree. -/
theorem multidegreePart_expand_of_ne (d : Multiset X) (t : FreeMagma X)
    (ht : weight (fun i : X => ({i} : Multiset X)) t ≠ d) :
    multidegreePart d (expand (R := R) t) = 0 := by
  classical
  ext xs
  by_cases h : (xs.toList : Multiset X) = d
  · rw [multidegreePart_apply_of_eq d _ xs h]
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact ht ((multiset_of_mem_expand_support t xs hmem).symm.trans h)
  · exact multidegreePart_apply_of_ne d _ xs h

/-- A multidegree projection keeps only Lie words with that multiset of leaves. -/
theorem multidegreePart_mem_span (d : Multiset X) (S : Set (FreeMagma X))
    {P : MonoidAlgebra R (FreeMonoid X)}
    (hP : P ∈ Submodule.span R (expand '' S)) :
    multidegreePart d P ∈ Submodule.span R
      (expand '' {t ∈ S | weight (fun i : X => ({i} : Multiset X)) t = d}) := by
  classical
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨t, ht, rfl⟩ := hP
    by_cases hd : weight (fun i : X => ({i} : Multiset X)) t = d
    · rw [multidegreePart_expand_of_eq d t hd]
      exact Submodule.subset_span ⟨t, ⟨ht, hd⟩, rfl⟩
    · rw [multidegreePart_expand_of_ne d t hd]
      exact Submodule.zero_mem _
  | zero => simp
  | add P Q _ _ ih ih' =>
    rw [map_add]
    exact Submodule.add_mem _ ih ih'
  | smul r P _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

theorem multidegreePart_mem_span_expand (d : Multiset X)
    {P : MonoidAlgebra R (FreeMonoid X)}
    (hP : P ∈ Submodule.span R (Set.range expand)) :
    multidegreePart d P ∈ Submodule.span R (Set.range expand) := by
  have h := multidegreePart_mem_span d Set.univ (by simpa only [Set.image_univ] using hP)
  apply (Submodule.span_mono (Set.image_subset_range _ _)) h

/-- A weight supported on one letter counts that letter among the leaves. -/
theorem weight_single_eq_count [DecidableEq X] (a : X) (t : FreeMagma X) :
    weight (fun i : X => if a = i then (1 : R) else 0) t =
      ((weight (fun i : X => ({i} : Multiset X)) t).count a : R) := by
  induction t using FreeMagma.rec with
  | of i =>
    simp only [weight, Multiset.count_singleton]
    split_ifs <;> simp
  | mul s t ih ih' => simp only [weight, Multiset.count_add, Nat.cast_add, ih, ih']

end Dynkin

end

end DimTor.Lie.pTor
