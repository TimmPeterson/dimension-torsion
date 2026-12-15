import DimTor.Grp.Bound.Quotient
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Additive tests and the linear part of a free-group element

The same square-ideal calculation identifies the second dimension subgroup
and bounds the filtration degree of the linear substitution.
-/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of lift)

variable {G X R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]

theorem additive_vanish (f : G → M) (hf : ∀ a b, f (a * b) = f a + f b)
    {x : MonoidAlgebra R G} (hx : x ∈ augmentationIdeal R G ^ 2) :
    extend R f x = 0 := by
  have he (g : G) (y : MonoidAlgebra R G) :
      extend R f ((of R G g - 1) * y) = lift R R G 1 y • f g := by
    induction y using MonoidAlgebra.induction_on with
    | hM b =>
      rw [sub_mul, one_mul, ← map_mul, map_sub, extend_of, extend_of, hf, add_sub_cancel_right,
        MonoidAlgebra.lift_of, MonoidHom.one_apply, one_smul]
    | hadd x y h k => rw [mul_add, map_add, h, k, map_add, add_smul]
    | hsmul r y h => rw [mul_smul_comm, map_smul, h, map_smul, smul_assoc]
  refine aug_succ_induction (C := fun z => extend R f z = 0) (n := 1) hx ?_ ?_ ?_
  · intro g y hy
    rw [Submodule.pow_one] at hy
    rw [he, show lift R R G 1 y = 0 from hy, zero_smul]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]
  · intro r a ha
    rw [map_smul, ha, smul_zero]

/-- Every element of the second integral dimension subgroup is a commutator product. -/
theorem dimension_two_le (G : Type*) [Group G] :
    dimensionSubgroup ℤ G 2 ≤ lowerCentralSeries G 1 := by
  intro g hg
  have h := additive_vanish (fun x : G => Additive.ofMul (Abelianization.of x))
    (fun a b => by dsimp only; rw [map_mul]; rfl) ((mem_dimensionSubgroup ℤ G).mp hg)
  rw [map_sub, extend_of, extend_one, map_one, sub_eq_zero] at h
  rw [lowerCentralSeries_one, ← Abelianization.ker_of]
  exact Additive.ofMul.injective h

/-- Linear extension of a letter assignment to an additive function on a free group. -/
def additiveWord {A : Type*} [AddCommGroup A] (f : X → A) (g : FreeGroup X) : A :=
  (FreeGroup.lift (fun x => Multiplicative.ofAdd (f x)) g).toAdd

section

variable {A : Type*} [AddCommGroup A] (f : X → A)

@[simp] theorem additiveWord_one : additiveWord f 1 = 0 := by simp [additiveWord]

@[simp] theorem additiveWord_of (x : X) : additiveWord f (FreeGroup.of x) = f x := by
  simp [additiveWord]

@[simp] theorem additiveWord_mul (g h : FreeGroup X) :
    additiveWord f (g * h) = additiveWord f g + additiveWord f h := by
  simp [additiveWord]

@[simp] theorem additiveWord_inv (g : FreeGroup X) :
    additiveWord f g⁻¹ = - additiveWord f g := by
  simp [additiveWord]

theorem additiveWord_central {g : FreeGroup X} (hg : g ∈ lowerCentralSeries (FreeGroup X) 1) :
    additiveWord f g = 0 :=
  Abelianization.commutator_subset_ker
    (FreeGroup.lift (fun x => Multiplicative.ofAdd (f x))) hg

end

/-- The linear approximation to `g - 1` in the integral free group ring. -/
def linearPart (g : FreeGroup X) : MonoidAlgebra ℤ (FreeGroup X) :=
  additiveWord (fun x => of ℤ _ (FreeGroup.of x) - 1) g

@[simp] theorem linearPart_one : linearPart (1 : FreeGroup X) = 0 := additiveWord_one _

@[simp] theorem linearPart_of (x : X) :
    linearPart (FreeGroup.of x) = of ℤ _ (FreeGroup.of x) - 1 := additiveWord_of _ x

@[simp] theorem linearPart_mul (g h : FreeGroup X) :
    linearPart (g * h) = linearPart g + linearPart h := additiveWord_mul _ _ _

@[simp] theorem linearPart_inv (g : FreeGroup X) : linearPart g⁻¹ = -linearPart g :=
  additiveWord_inv _ _

theorem linearPart_central {g : FreeGroup X} (hg : g ∈ lowerCentralSeries (FreeGroup X) 1) :
    linearPart g = 0 := additiveWord_central _ hg

theorem linearPart_mem (g : FreeGroup X) :
    linearPart g ∈ augmentationIdeal ℤ (FreeGroup X) := by
  induction g with
  | C1 => rw [linearPart_one]; exact Ideal.zero_mem _
  | of x => rw [linearPart_of]; exact of_sub_one_mem_augmentationIdeal _ _ _
  | inv_of x hx => rw [linearPart_inv]; exact (augmentationIdeal ℤ (FreeGroup X)).neg_mem hx
  | mul g h hg hh => rw [linearPart_mul]; exact Ideal.add_mem _ hg hh

/-- First-order approximation, over the integers. -/
theorem linearPart_approx (g : FreeGroup X) :
    of ℤ _ g - 1 - linearPart g ∈ augmentationIdeal ℤ (FreeGroup X) ^ 2 := by
  let I := augmentationIdeal ℤ (FreeGroup X)
  let D := fun h : FreeGroup X => of ℤ _ h - 1 - linearPart h
  have prod (u v : FreeGroup X) : D (u * v) - (D u + D v) ∈ I ^ 2 := by
    have hu := of_sub_one_mem_augmentationIdeal ℤ _ u
    have hv := of_sub_one_mem_augmentationIdeal ℤ _ v
    rw [show D (u * v) - (D u + D v) = (of ℤ _ u - 1) * (of ℤ _ v - 1) by
      unfold D
      rw [linearPart_mul, map_mul, sub_mul, mul_sub, mul_one, one_mul]
      abel]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
    exact Ideal.mul_mem_mul hu hv
  change D g ∈ I ^ 2
  have h1 : D 1 = 0 := by simp only [D, map_one, linearPart_one, sub_self]
  induction g with
  | C1 => rw [h1]; exact Submodule.zero_mem _
  | of x => simp only [D, linearPart_of, sub_self, Submodule.zero_mem]
  | inv_of x hx =>
    have h := prod (FreeGroup.of x) (FreeGroup.of x)⁻¹
    rw [mul_inv_cancel, h1, zero_sub, Submodule.neg_mem_iff] at h
    simpa only [add_sub_cancel_left] using (I ^ 2).sub_mem h hx
  | mul u v hu hv =>
    simpa only [sub_add_cancel] using (I ^ 2).add_mem (prod u v) ((I ^ 2).add_mem hu hv)

variable {A : Type*} [Ring A] [Algebra ℚ A] {J : Ideal A}

theorem Filtered.additive (f : G → A) (hf : ∀ a b, f (a * b) = f a + f b)
    (hJ : ∀ a, f a ∈ J) : Filtered J f := by
  intro n x hx
  match n with
  | 0 => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | 1 =>
    rw [Submodule.pow_one]
    clear hx
    induction x using MonoidAlgebra.induction_on with
    | hM g => rw [extend_of]; exact hJ g
    | hadd x y hx hy => rw [map_add]; exact J.add_mem hx hy
    | hsmul r x hx => rw [map_smul]; exact ideal_smul hx _
  | n + 2 =>
    rw [additive_vanish f hf ((augmentationIdeal ℚ G).pow_le_pow_right (by omega : 2 ≤ n + 2) hx)]
    exact Submodule.zero_mem _

theorem Filtered.add {f g : G → A} (hf : Filtered J f) (hg : Filtered J g) :
    Filtered J (fun y => f y + g y) := by
  intro n x hx
  rw [extend_add, LinearMap.add_apply]
  exact (J ^ n).add_mem (hf hx) (hg hx)

end

end DimTor.Grp.Bound
