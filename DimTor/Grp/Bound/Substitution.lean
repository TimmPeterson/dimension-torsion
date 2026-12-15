import DimTor.Grp.Bound.LinearPart

/-! # Substituting full and linear increments into the last layer -/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of lift lift_of)

variable {G X ι A : Type*} [Group G] [Ring A] [Algebra ℚ A] {J : Ideal A} [J.IsTwoSided]

/-- On the `n`th power, changing a substitution by terms of degree two changes
its value only in degree at least `n+1`. -/
theorem lift_compare (f g : G →* A) (hf : ∀ a, f a - 1 ∈ J) (hg : ∀ a, g a - 1 ∈ J)
    (he : ∀ a, f a - g a ∈ J ^ 2)
    {n : ℕ} {x : MonoidAlgebra ℚ G} (hx : x ∈ augmentationIdeal ℚ G ^ n) :
    lift ℚ A G f x - lift ℚ A G g x ∈ J ^ (n + 1) := by
  induction n generalizing x with
  | zero =>
    rw [Submodule.pow_one]
    clear hx
    induction x using MonoidAlgebra.induction_on with
    | hM a =>
      rw [lift_of, lift_of]
      simpa only [Submodule.pow_one] using J.pow_le_pow_right (by decide : 1 ≤ 2) (he a)
    | hadd x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact J.add_mem hx hy
    | hsmul r x hx =>
      rw [map_smul, map_smul, ← smul_sub]
      exact ideal_smul hx _
  | succ n ih =>
    refine aug_succ_induction (C := fun z => lift ℚ A G f z - lift ℚ A G g z ∈ J ^ (n + 1 + 1))
      hx ?_ ?_ ?_
    · intro a y hy
      rw [map_mul, map_mul, map_sub, map_sub, lift_of, lift_of, map_one, map_one]
      have h₁ := ideal_mul_pow (he a) (lift_mem J f hf hy)
      have h₂ := ideal_mul_pow (show g a - 1 ∈ J ^ 1 by rw [Submodule.pow_one]; exact hg a) (ih hy)
      rw [show 2 + n = n + 1 + 1 by omega] at h₁
      rw [show 1 + (n + 1) = n + 1 + 1 by omega] at h₂
      convert (J ^ (n + 1 + 1)).add_mem h₁ h₂ using 1
      noncomm_ring
    · intro u v hu hv
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu hv
    · intro r u hu
      rw [map_smul, map_smul, ← smul_sub]
      exact ideal_smul hu _

omit [Algebra ℚ A] in
theorem free_sub_mem (f g : FreeGroup ι →* A)
    (he : ∀ a, f (FreeGroup.of a) - g (FreeGroup.of a) ∈ J) (w : FreeGroup ι) :
    f w - g w ∈ J := by
  let q := (Ideal.Quotient.mk J).toMonoidHom
  have h : q.comp f = q.comp g := by
    apply FreeGroup.ext_hom
    intro a
    exact Ideal.Quotient.eq.mpr (he a)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h w)

variable (N : ℕ)

def linearValue (u : FreeGroup X) : Cut (FreeGroup X) N := 1 + toCut _ N (linearPart u)

theorem linearValue_near (u : FreeGroup X) :
    linearValue N u - 1 ∈ pos (FreeGroup X) N := by
  rw [linearValue, add_sub_cancel_left]
  simpa only [Submodule.pow_one] using toCut_mem (FreeGroup X) N (k := 1)
    (x := linearPart u) (by rw [Submodule.pow_one]; exact linearPart_mem u)

def linearUnit (u : FreeGroup X) : (Cut (FreeGroup X) N)ˣ :=
  (show IsUnit (linearValue N u) by
    have h := (nil_of_mem (pos_pow (FreeGroup X) N) (linearValue_near N u)).isUnit_one_add
    rwa [add_comm, sub_add_cancel] at h).unit

/-- Evaluate a word by substituting `1 + linearPart (U i)` for the letter `i`. -/
def linearWord (U : ι → FreeGroup X) : FreeGroup ι →* Cut (FreeGroup X) N :=
  (Units.coeHom _).comp (FreeGroup.lift fun i => linearUnit N (U i))

/-- Evaluate the same word at the group elements `U i`. -/
def fullWord (U : ι → FreeGroup X) : FreeGroup ι →* Cut (FreeGroup X) N :=
  (rho _ N).comp (FreeGroup.lift U)

@[simp] theorem linearWord_of (U : ι → FreeGroup X) (i : ι) :
    linearWord N U (FreeGroup.of i) = linearValue N (U i) := by
  rw [linearWord, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  change (linearUnit N (U i) : Cut (FreeGroup X) N) = _
  unfold linearUnit
  exact IsUnit.unit_spec _

@[simp] theorem fullWord_of (U : ι → FreeGroup X) (i : ι) :
    fullWord N U (FreeGroup.of i) = rho _ N (U i) := by
  rw [fullWord, MonoidHom.comp_apply, FreeGroup.lift_apply_of]

theorem linearWord_near (U : ι → FreeGroup X) (w : FreeGroup ι) :
    linearWord N U w - 1 ∈ pos (FreeGroup X) N := by
  apply free_sub_mem (linearWord N U) 1 _ w
  intro i
  rw [linearWord_of]
  exact linearValue_near N (U i)

theorem fullWord_near (U : ι → FreeGroup X) (w : FreeGroup ι) :
    fullWord N U w - 1 ∈ pos (FreeGroup X) N :=
  rho_sub_one _ _ _

theorem full_linear (U : ι → FreeGroup X) (w : FreeGroup ι) :
    fullWord N U w - linearWord N U w ∈ pos (FreeGroup X) N ^ 2 := by
  apply free_sub_mem _ _ _ w
  intro i
  rw [fullWord_of, linearWord_of, linearValue, ← sub_sub]
  have h := toCut_mem (FreeGroup X) N (linearPart_approx (U i))
  rwa [map_sub, map_sub, toCut_of, map_one] at h

theorem linearValue_filtered (r : FreeGroup X →* FreeGroup X) :
    Filtered (pos (FreeGroup X) N) (fun u => linearValue N (r u)) := by
  unfold linearValue
  apply Filtered.one.add
  apply Filtered.additive
  · intro a b
    rw [map_mul, linearPart_mul, map_add]
  · intro a
    simpa only [linearValue, add_sub_cancel_left] using linearValue_near N (r a)

theorem last_substitution (U : ι → FreeGroup X) {d : ℕ} {P : MonoidAlgebra ℚ (FreeGroup ι)}
    (hP : P ∈ augmentationIdeal ℚ (FreeGroup ι) ^ d) :
    lift ℚ _ _ (fullWord (d + 1) U) P = lift ℚ _ _ (linearWord (d + 1) U) P := by
  have h := lift_compare _ _ (fullWord_near (d + 1) U) (linearWord_near (d + 1) U)
    (full_linear (d + 1) U) hP
  rwa [pos_pow, Submodule.mem_bot, sub_eq_zero] at h

end

end DimTor.Grp.Bound
