import DimTor.Grp.Naturality
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Rat

/-!
# Linear tests on powers of the augmentation ideal

We use the additive extension of a function on a group, including functions
which do not respect multiplication. The induction principles here work for
left ideals in the noncommutative group algebra.
-/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of of_apply single lift lift_of mapRingHom)

variable {R G H : Type*} [CommRing R] [Group G] [Group H]

/-- Linear extension from the group basis. -/
def extend (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (f : G → M) : MonoidAlgebra R G →ₗ[R] M :=
  Finsupp.linearCombination R f

@[simp]
theorem extend_of {M : Type*} [AddCommGroup M] [Module R M] (f : G → M) (g : G) :
    extend R f (of R G g) = f g := by
  exact (Finsupp.linearCombination_single (v := f) R 1 g).trans (one_smul R _)

@[simp]
theorem extend_one {M : Type*} [AddCommGroup M] [Module R M] (f : G → M) :
    extend R f 1 = f 1 := by
  simpa only [map_one] using extend_of (R := R) f 1

/-- Linear maps out of a group ring agree if they agree on group elements. -/
theorem linear_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : MonoidAlgebra R G →ₗ[R] M} (h : ∀ a, f (of R G a) = g (of R G a)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using MonoidAlgebra.induction_on with
  | hM a => exact h a
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- The algebra homomorphism induced by a group homomorphism. -/
def induced (R : Type*) [CommRing R] (f : G →* H) :
    MonoidAlgebra R G →ₐ[R] MonoidAlgebra R H :=
  MonoidAlgebra.lift R _ _ ((of R H).comp f)

@[simp]
theorem induced_of (f : G →* H) (g : G) :
    induced R f (of R G g) = of R H (f g) := by
  simp [induced]

theorem induced_mem (f : G →* H) {n : ℕ} {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationIdeal R G ^ n) :
    induced R f x ∈ augmentationIdeal R H ^ n :=
  ideal_pow_le_comap (induced R f).toRingHom _ _ (augmentationIdeal_map_le f) n hx

/-- Each element of the augmentation ideal is a linear combination of group differences. -/
theorem aug_induction {C : MonoidAlgebra R G → Prop}
    {x : MonoidAlgebra R G} (hx : x ∈ augmentationIdeal R G)
    (diff : ∀ g, C (of R G g - 1))
    (add : ∀ u v, C u → C v → C (u + v))
    (smul : ∀ (r : R) u, C u → C (r • u)) : C x := by
  let ε := lift R R G 1
  have he : ε x = 0 := hx
  suffices C (x - ε x • (1 : MonoidAlgebra R G)) by
    simpa only [he, zero_smul, sub_zero] using this
  clear hx he
  induction x using MonoidAlgebra.induction_on with
  | hM g => simpa [ε] using diff g
  | hadd u v hu hv =>
    rw [map_add, add_smul, add_sub_add_comm]
    exact add _ _ hu hv
  | hsmul r u hu =>
    rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub]
    exact smul _ _ hu

/-- Reduce a test on the next power to left multiplication by one difference. -/
theorem aug_succ_induction {n : ℕ} {C : MonoidAlgebra R G → Prop}
    {x : MonoidAlgebra R G} (hx : x ∈ augmentationIdeal R G ^ (n + 1))
    (step : ∀ g y, y ∈ augmentationIdeal R G ^ n → C ((of R G g - 1) * y))
    (add : ∀ u v, C u → C v → C (u + v))
    (smul : ∀ (r : R) u, C u → C (r • u)) : C x := by
  rw [Ideal.IsTwoSided.pow_succ] at hx
  refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) add
  exact aug_induction (C := fun a => C (a * v)) hu (fun g => step g v hv)
    (fun a b ha hb => by dsimp only; rw [add_mul]; exact add _ _ ha hb)
    (fun r a ha => by dsimp only; rw [smul_mul_assoc]; exact smul _ _ ha)

theorem ideal_smul {A : Type*} [Ring A] [Algebra R A] {I : Ideal A} {x : A}
    (hx : x ∈ I) (r : R) : r • x ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ hx

theorem ideal_mul_pow {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {i j : ℕ} {x y : A} (hx : x ∈ I ^ i) (hy : y ∈ I ^ j) : x * y ∈ I ^ (i + j) := by
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul hx hy

theorem ideal_pow_mem {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {x : A} (hx : x ∈ I) (n : ℕ) : x ^ n ∈ I ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ]
    exact ideal_mul_pow ih (by simpa only [Submodule.pow_one] using hx)

theorem lift_mem {A : Type*} [Ring A] [Algebra R A] (I : Ideal A) [I.IsTwoSided]
    (f : G →* A) (hf : ∀ g, f g - 1 ∈ I) {n : ℕ} {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationIdeal R G ^ n) : lift R A G f x ∈ I ^ n := by
  refine ideal_pow_le_comap (lift R A G f).toRingHom (augmentationIdeal R G) I ?_ n hx
  intro y hy
  change lift R A G f y ∈ I
  refine aug_induction (C := fun z => lift R A G f z ∈ I) hy ?_ ?_ ?_
  · intro g
    rw [map_sub, lift_of, map_one]
    exact hf g
  · intro a b ha hb
    rw [map_add]
    exact I.add_mem ha hb
  · intro r a ha
    rw [map_smul]
    exact ideal_smul ha r

/-- Extension of coefficients to the rationals. -/
def ratMap (G : Type*) [Group G] : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G :=
  mapRingHom G (Int.castRingHom ℚ)

@[simp]
theorem ratMap_of (g : G) : ratMap G (of ℤ G g) = of ℚ G g := by
  simp [ratMap, of_apply]

theorem ratMap_mem {n : ℕ} {x : MonoidAlgebra ℤ G} (hx : x ∈ augmentationIdeal ℤ G ^ n) :
    ratMap G x ∈ augmentationIdeal ℚ G ^ n := by
  refine ideal_pow_le_comap (ratMap G) _ _ ?_ n hx
  intro y hy
  change ratMap G y ∈ augmentationIdeal ℚ G
  refine aug_induction (C := fun z => ratMap G z ∈ augmentationIdeal ℚ G) hy ?_ ?_ ?_
  · intro g
    rw [map_sub, ratMap_of, map_one]
    exact of_sub_one_mem_augmentationIdeal _ _ _
  · intro a b ha hb
    rw [map_add]
    exact (augmentationIdeal ℚ G).add_mem ha hb
  · intro r a ha
    rw [Algebra.smul_def, map_mul]
    exact (augmentationIdeal ℚ G).mul_mem_left _ ha

/-- Rational powers of the augmentation ideal are spanned by the integral powers. -/
theorem rat_induction {n : ℕ} {C : MonoidAlgebra ℚ G → Prop}
    {x : MonoidAlgebra ℚ G} (hx : x ∈ augmentationIdeal ℚ G ^ n)
    (int : ∀ y, y ∈ augmentationIdeal ℤ G ^ n → C (ratMap G y))
    (add : ∀ u v, C u → C v → C (u + v))
    (smul : ∀ (r : ℚ) u, C u → C (r • u)) : C x := by
  induction n generalizing x C with
  | zero =>
    clear hx
    refine MonoidAlgebra.induction_on x (fun g => ?_) add smul
    rw [← ratMap_of]
    exact int _ (by simp [Submodule.pow_zero, Ideal.one_eq_top])
  | succ n ih =>
    refine aug_succ_induction hx (fun g y hy => ?_) add smul
    refine ih (C := fun u => C ((of ℚ G g - 1) * u)) hy ?_ ?_ ?_
    · intro v hv
      rw [← ratMap_of, ← map_one (ratMap G), ← map_sub, ← map_mul]
      apply int
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (of_sub_one_mem_augmentationIdeal _ _ _) hv
    · intro u v hu hv
      rw [mul_add]
      exact add _ _ hu hv
    · intro r u hu
      rw [mul_smul_comm]
      exact smul _ _ hu

end

end DimTor.Grp.Bound
