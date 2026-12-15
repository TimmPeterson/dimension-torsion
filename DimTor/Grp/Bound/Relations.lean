import DimTor.Grp.Bound.LastLayer

/-!
# Lifting a dimension relation to a free presentation

Use the integer coefficients of a group-ring element in the kernel as
weights for both tuples. The first tuple consists of its support. A fixed
section applied to the image of that support gives the second tuple.
-/

namespace DimTor.Grp.Bound

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MonoidAlgebra (of)

universe u v

variable {F : Type u} {G : Type v} [Group F] [Group G]

theorem lift_aug_pow (π : F →* G) (hπ : Function.Surjective π)
    {n : ℕ} {x : MonoidAlgebra ℤ G} (hx : x ∈ augmentationIdeal ℤ G ^ n) :
    ∃ t ∈ augmentationIdeal ℤ F ^ n, induced ℤ π t = x := by
  induction n generalizing x with
  | zero =>
    simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_and]
    clear hx
    induction x using MonoidAlgebra.induction_on with
    | hM a =>
      obtain ⟨b, rfl⟩ := hπ a
      exact ⟨of ℤ _ b, induced_of _ _⟩
    | hadd x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩
    | hsmul r x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact ⟨r • u, map_smul _ _ _⟩
  | succ n ih =>
    refine aug_succ_induction (C := fun z => ∃ t ∈ augmentationIdeal ℤ F ^ (n + 1),
      induced ℤ π t = z) hx ?_ ?_ ?_
    · intro a y hy
      obtain ⟨b, rfl⟩ := hπ a
      obtain ⟨u, hu, rfl⟩ := ih hy
      refine ⟨(of ℤ _ b - 1) * u, ?_, by rw [map_mul, map_sub, induced_of, map_one]⟩
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (of_sub_one_mem_augmentationIdeal _ _ _) hu
    · rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u + v, Submodule.add_mem _ hu hv, map_add _ _ _⟩
    · rintro r y ⟨u, hu, rfl⟩
      exact ⟨r • u, ideal_smul hu r, map_smul _ _ _⟩

private theorem expand_support (x : MonoidAlgebra ℤ F) :
    ∑ i : x.support, x i • of ℤ F i = x := by
  rw [Finset.sum_coe_sort x.support (fun i => x i • of ℤ F i)]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  exact MonoidAlgebra.sum_single x

private theorem relation_of_integral {ι : Type*} [Fintype ι] {n : ℕ} (z : ι → ℤ)
    (u : ι → F) (w : F)
    (h : (∑ i, z i • of ℤ F (u i)) - (of ℤ F w - 1) ∈ augmentationIdeal ℤ F ^ n) :
    Relation n z u w := by
  have he := ratMap_mem h
  unfold Relation
  simpa only [map_sub, map_sum, map_zsmul, ratMap_of, map_one, Int.cast_smul_eq_zsmul] using he

/-- Lift a dimension relation to two weighted tuples representing `w - 1` and
`0` modulo `Iⁿ`, with equal images in the target group at every index. -/
theorem matching_relations (π : F →* G) (hπ : Function.Surjective π) {n : ℕ} {w : F}
    (hw : π w ∈ dimensionSubgroup ℤ G n) :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → ℤ) (U V : ι → F),
      Relation n z U w ∧ Relation n z V 1 ∧ ∀ i, π (U i) = π (V i) := by
  classical
  obtain ⟨t, ht, he⟩ := lift_aug_pow π hπ ((mem_dimensionSubgroup ℤ G).mp hw)
  let x := of ℤ F w - 1 - t
  let z : x.support → ℤ := fun i => x i
  let U : x.support → F := fun i => i
  let V : x.support → F := fun i => Function.surjInv hπ (π (U i))
  have hk : induced ℤ π x = 0 := by
    unfold x
    rw [map_sub, map_sub, induced_of, map_one, he, sub_self]
  have hu : ∑ i, z i • of ℤ F (U i) = x := expand_support x
  have hv : ∑ i, z i • of ℤ F (V i) = 0 := by
    let ψ := extend ℤ (fun g => of ℤ F (Function.surjInv hπ g))
    have h := congrArg ψ hk
    rw [← hu] at h
    simpa only [ψ, map_sum, map_smul, induced_of, extend_of, map_zero] using h
  refine ⟨x.support, inferInstance, z, U, V, relation_of_integral _ _ _ ?_,
    relation_of_integral _ _ _ ?_, fun _ => (Function.surjInv_eq _ _).symm⟩
  · rw [hu]
    unfold x
    rw [sub_right_comm, sub_self, zero_sub]
    exact Submodule.neg_mem _ ht
  · rw [hv, map_one, sub_self, sub_zero]
    exact Submodule.zero_mem _

/-- A presentation with the two properties of a diagonal abelian presentation
used in the last-layer argument. -/
structure Presentation (X : Type u) (G : Type v) [Group G] where
  π : FreeGroup X →* G
  surj : Function.Surjective π
  c : X → ℕ
  powers : ∀ i, π (FreeGroup.of i) ^ c i ∈ lowerCentralSeries G 1
  linear : ∀ k u v, π u = π v → ∃ t,
    linearPart (retain c k u) - linearPart (retain c k v) = k • t

/-- The power inclusion for a group given by an adapted finite alphabet. -/
theorem Presentation.power {X : Type u} [Finite X] (P : Presentation X G)
    {s : ℕ} {x : G} (hx : x ∈ dimensionSubgroup ℤ G (s + 2)) :
    x ^ bound s ∈ lowerCentralSeries G (s + 1) := by
  have hx' := dimension_two_le G (dimensionSubgroup_antitone ℤ G (by omega : 2 ≤ s + 2) hx)
  rw [← lowerCentralSeries_map_eq P.π P.surj] at hx'
  obtain ⟨w, hw, rfl⟩ := hx'
  obtain ⟨ι, _, z, U, V, hu, hv, he⟩ := matching_relations P.π P.surj hx
  exact power_of_relations P.π P.c P.powers P.linear hw hu hv he

end

end DimTor.Grp.Bound
