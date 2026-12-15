import DimTor.Grp.Bound.Augmentation
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Reduction to finite alphabets

A single membership in a power of the augmentation ideal involves finitely
many group elements. They can be used in any subgroup containing them.
-/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of)

universe u

variable {G : Type u} [Group G]

private def Small (n : ℕ) (x : MonoidAlgebra ℤ G) : Prop :=
  ∃ S : Finset G, ∀ H : Subgroup G, (∀ a ∈ S, a ∈ H) →
    ∃ y ∈ augmentationIdeal ℤ H ^ n, induced ℤ H.subtype y = x

private theorem Small.add {n : ℕ} {x y : MonoidAlgebra ℤ G} (hx : Small n x) (hy : Small n y) :
    Small n (x + y) := by
  classical
  obtain ⟨S, hS⟩ := hx
  obtain ⟨T, hT⟩ := hy
  refine ⟨S ∪ T, fun H hH => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hS H (fun a ha => hH a (Finset.mem_union_left _ ha))
  obtain ⟨v, hv, rfl⟩ := hT H (fun a ha => hH a (Finset.mem_union_right _ ha))
  exact ⟨u + v, Submodule.add_mem _ hu hv, map_add _ _ _⟩

private theorem Small.smul {n : ℕ} {x : MonoidAlgebra ℤ G} (hx : Small n x) (r : ℤ) :
    Small n (r • x) := by
  obtain ⟨S, hS⟩ := hx
  refine ⟨S, fun H hH => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hS H hH
  exact ⟨r • u, ideal_smul hu r, map_smul _ _ _⟩

private theorem small_of_mem {n : ℕ} {x : MonoidAlgebra ℤ G} (hx : x ∈ augmentationIdeal ℤ G ^ n) :
    Small n x := by
  classical
  induction n generalizing x with
  | zero =>
    clear hx
    refine MonoidAlgebra.induction_on x ?_ (fun _ _ => Small.add) (fun r _ h => h.smul r)
    intro a
    refine ⟨{a}, fun H hH => ⟨of ℤ H ⟨a, hH a (Finset.mem_singleton_self _)⟩, ?_, induced_of _ _⟩⟩
    simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    refine aug_succ_induction (C := Small (n + 1)) hx ?_ (fun _ _ => Small.add)
      (fun r _ h => h.smul r)
    intro a y hy
    obtain ⟨S, hS⟩ := ih hy
    refine ⟨insert a S, fun H hH => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hS H (fun b hb => hH b (Finset.mem_insert_of_mem hb))
    let b : H := ⟨a, hH a (Finset.mem_insert_self _ _)⟩
    refine ⟨(of ℤ H b - 1) * u, ?_, ?_⟩
    · rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (of_sub_one_mem_augmentationIdeal _ _ _) hu
    · rw [map_mul, map_sub, induced_of, map_one]
      rfl

private theorem subtype_injective (H : Subgroup G) : Function.Injective (induced ℤ H.subtype) := by
  have he : induced ℤ H.subtype = MonoidAlgebra.mapDomainAlgHom ℤ ℤ H.subtype := by
    apply MonoidAlgebra.algHom_ext
    intro g
    change induced ℤ H.subtype (of ℤ H g) = _
    rw [induced_of, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    rfl
  rw [he]
  exact MonoidAlgebra.mapDomain_injective H.subtype_injective

/-- A membership in `Dₙ(G)` already holds in a finitely generated subgroup of `G`. -/
theorem finite_reduction {x : G} {n : ℕ} (hx : x ∈ dimensionSubgroup ℤ G n) :
    ∃ (H : Subgroup G) (X : Type u) (_ : Finite X) (π : FreeGroup X →* H),
      Function.Surjective π ∧ ∃ y : H, y.val = x ∧ y ∈ dimensionSubgroup ℤ H n := by
  classical
  obtain ⟨S, hS⟩ := small_of_mem ((mem_dimensionSubgroup ℤ G).mp hx)
  let T := insert x S
  let f := FreeGroup.lift (fun a : T => (a.val : G))
  let H := f.range
  have hH (a : G) (ha : a ∈ T) : a ∈ H := ⟨FreeGroup.of ⟨a, ha⟩, FreeGroup.lift_apply_of⟩
  obtain ⟨u, hu, he⟩ := hS H (fun a ha => hH a (Finset.mem_insert_of_mem ha))
  let y : H := ⟨x, hH x (Finset.mem_insert_self _ _)⟩
  refine ⟨H, T, inferInstance, f.rangeRestrict, f.rangeRestrict_surjective, y, rfl, ?_⟩
  have hy : of ℤ H y - 1 = u := by
    apply subtype_injective H
    rw [map_sub, induced_of, map_one, he]
    rfl
  rwa [mem_dimensionSubgroup, hy]

end

end DimTor.Grp.Bound
