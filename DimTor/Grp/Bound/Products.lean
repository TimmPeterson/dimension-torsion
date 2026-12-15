import DimTor.Grp.Bound.Augmentation

/-!
# The product filtration and polynomial tests

In the group algebra of a product, the augmentation filtration is the total
filtration of the two factors. This proves a product rule for filtered tests.
It also explains why evaluating at a group-like element respects products.
-/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of lift lift_of)

variable {G H : Type*} [Group G] [Group H]

abbrev left (G H : Type*) [Group G] [Group H] :=
  induced (G := G) (H := G × H) ℚ (MonoidHom.inl G H)

abbrev right (G H : Type*) [Group G] [Group H] :=
  induced (G := H) (H := G × H) ℚ (MonoidHom.inr G H)

/-- The coproduct, expressed in the group ring of the direct product. -/
abbrev diagonal (G : Type*) [Group G] :=
  induced (G := G) (H := G × G) ℚ ((MonoidHom.id G).prod (MonoidHom.id G))

theorem left_right_of (a : G) (b : H) :
    left G H (of ℚ G a) * right G H (of ℚ H b) = of ℚ (G × H) (a, b) := by
  rw [left, right, induced_of, induced_of, ← map_mul]
  simp

theorem commute_left_right (x : MonoidAlgebra ℚ G) (y : MonoidAlgebra ℚ H) :
    Commute (left G H x) (right G H y) := by
  change left G H x * right G H y = right G H y * left G H x
  induction x using MonoidAlgebra.induction_on with
  | hM a =>
    induction y using MonoidAlgebra.induction_on with
    | hM b =>
      rw [left_right_of, right, left, induced_of, induced_of, ← map_mul]
      simp
    | hadd x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
    | hsmul r x hx => rw [map_smul, mul_smul_comm, smul_mul_assoc, hx]
  | hadd x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | hsmul r x hx => rw [map_smul, mul_smul_comm, smul_mul_assoc, hx]

/-- It suffices to test a linear condition on products with the specified total degree. -/
theorem prod_induction {n : ℕ} {C : MonoidAlgebra ℚ (G × H) → Prop}
    {x : MonoidAlgebra ℚ (G × H)} (hx : x ∈ augmentationIdeal ℚ (G × H) ^ n)
    (pair : ∀ i j, i + j = n → ∀ u ∈ augmentationIdeal ℚ G ^ i,
      ∀ v ∈ augmentationIdeal ℚ H ^ j, C (left G H u * right G H v))
    (add : ∀ u v, C u → C v → C (u + v))
    (smul : ∀ (r : ℚ) u, C u → C (r • u)) : C x := by
  induction n generalizing x C with
  | zero =>
    clear hx
    refine MonoidAlgebra.induction_on x ?_ add smul
    rintro ⟨a, b⟩
    rw [← left_right_of]
    exact pair 0 0 rfl _ (by simp [Submodule.pow_zero, Ideal.one_eq_top])
      _ (by simp [Submodule.pow_zero, Ideal.one_eq_top])
  | succ n ih =>
    refine aug_succ_induction hx ?_ add smul
    rintro ⟨a, b⟩ y hy
    refine ih (C := fun z => C ((of ℚ (G × H) (a, b) - 1) * z)) hy ?_
      (fun p q hp hq => by dsimp only; rw [mul_add]; exact add _ _ hp hq)
      (fun r p hp => by dsimp only; rw [mul_smul_comm]; exact smul _ _ hp)
    intro i j hij u hu v hv
    have hu' : (of ℚ G a - 1) * u ∈ augmentationIdeal ℚ G ^ (i + 1) := by
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (of_sub_one_mem_augmentationIdeal _ _ _) hu
    have hv' : (of ℚ H b - 1) * v ∈ augmentationIdeal ℚ H ^ (j + 1) := by
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (of_sub_one_mem_augmentationIdeal _ _ _) hv
    have e : (of ℚ (G × H) (a, b) - 1) * (left G H u * right G H v) =
        left G H ((of ℚ G a - 1) * u) * right G H (of ℚ H b * v) +
          left G H u * right G H ((of ℚ H b - 1) * v) := by
      rw [← left_right_of, sub_mul, one_mul, mul_assoc,
        (commute_left_right u (of ℚ H b)).symm.left_comm,
        ← mul_assoc, ← map_mul, ← map_mul]
      simp only [sub_mul, one_mul, map_sub, sub_mul, mul_sub]
      abel
    rw [e]
    exact add _ _
      (pair (i + 1) j (by omega) _ hu' _ ((augmentationIdeal ℚ H ^ j).mul_mem_left _ hv))
      (pair i (j + 1) (by omega) _ hu _ hv')

variable {A : Type*} [Ring A] [Algebra ℚ A] {J : Ideal A} [J.IsTwoSided]

theorem extend_pair (f : G → A) (g : H → A) (u : MonoidAlgebra ℚ G) (v : MonoidAlgebra ℚ H) :
    extend ℚ (fun x : G × H => f x.1 * g x.2) (left G H u * right G H v) =
      extend ℚ f u * extend ℚ g v := by
  induction u using MonoidAlgebra.induction_on with
  | hM a =>
    induction v using MonoidAlgebra.induction_on with
    | hM b => rw [left_right_of, extend_of, extend_of, extend_of]
    | hadd x y hx hy => rw [map_add, mul_add, map_add, hx, hy, map_add, mul_add]
    | hsmul r x hx => rw [map_smul, mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
  | hadd x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, add_mul]
  | hsmul r x hx => rw [map_smul, smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

theorem extend_diagonal (f g : G → A) (x : MonoidAlgebra ℚ G) :
    extend ℚ (fun y : G × G => f y.1 * g y.2) (diagonal G x) =
      extend ℚ (fun y => f y * g y) x := by
  induction x using MonoidAlgebra.induction_on with
  | hM a => rw [diagonal, induced_of, extend_of, extend_of]; rfl
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | hsmul r x hx => rw [map_smul, map_smul, hx, map_smul]

/-- A function whose linear extension respects the augmentation filtration. -/
def Filtered (J : Ideal A) (f : G → A) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃x : MonoidAlgebra ℚ G⦄, x ∈ augmentationIdeal ℚ G ^ n → extend ℚ f x ∈ J ^ n

namespace Filtered

variable {f g : G → A}

theorem pair {h : H → A} (hf : Filtered J f) (hh : Filtered J h) :
    Filtered J (fun y : G × H => f y.1 * h y.2) := by
  intro n x hx
  refine prod_induction (C := fun z => extend ℚ (fun y : G × H => f y.1 * h y.2) z ∈ J ^ n)
    hx ?_ ?_ ?_
  · rintro i j rfl u hu v hv
    rw [extend_pair]
    exact ideal_mul_pow (hf hu) (hh hv)
  · intro u v hu hv
    rw [map_add]
    exact (J ^ n).add_mem hu hv
  · intro r u hu
    rw [map_smul]
    exact ideal_smul hu _

theorem mul (hf : Filtered J f) (hg : Filtered J g) :
    Filtered J (fun y => f y * g y) := by
  intro n x hx
  rw [← extend_diagonal]
  exact hf.pair hg (induced_mem _ hx)

theorem hom (f : G →* A) (hf : ∀ g, f g - 1 ∈ J) : Filtered J f := by
  have he : extend ℚ f = (lift ℚ A G f).toLinearMap := by
    apply linear_ext
    intro g
    rw [extend_of, AlgHom.toLinearMap_apply, lift_of]
  intro n x hx
  rw [he]
  exact lift_mem J f hf hx

theorem one : Filtered J (fun _ : G => (1 : A)) :=
  hom (1 : G →* A) (by simp)

theorem pow (hf : Filtered J f) (n : ℕ) : Filtered J (fun y => f y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

omit [J.IsTwoSided] in
theorem vanishes {N : ℕ} (hf : Filtered J f) (hJ : J ^ N = ⊥) {P : MonoidAlgebra ℚ G}
    (hP : P ∈ augmentationIdeal ℚ G ^ N) : extend ℚ f P = 0 := by
  have h := hf hP
  rwa [hJ, Submodule.mem_bot] at h

end Filtered

theorem extend_add (f g : G → A) :
    extend ℚ (fun y => f y + g y) = extend ℚ f + extend ℚ g :=
  linear_ext fun a => by simp only [LinearMap.add_apply, extend_of]

theorem extend_sub (f g : G → A) :
    extend ℚ (fun y => f y - g y) = extend ℚ f - extend ℚ g :=
  linear_ext fun a => by simp only [LinearMap.sub_apply, extend_of]

theorem extend_smul (r : ℚ) (f : G → A) :
    extend ℚ (fun y => r • f y) = r • extend ℚ f :=
  linear_ext fun a => by simp only [LinearMap.smul_apply, extend_of]

theorem extend_sum {ι : Type*} (s : Finset ι) (f : ι → G → A) (P : MonoidAlgebra ℚ G) :
    extend ℚ (fun y => ∑ i ∈ s, f i y) P = ∑ i ∈ s, extend ℚ (f i) P := by
  induction P using MonoidAlgebra.induction_on with
  | hM a => simp only [extend_of]
  | hadd x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
  | hsmul r x hx => simp only [map_smul, hx, Finset.smul_sum]

namespace Filtered

variable {f g : G → A}

omit [J.IsTwoSided]
theorem sub (hf : Filtered J f) (hg : Filtered J g) :
    Filtered J (fun y => f y - g y) := by
  intro n x hx
  rw [extend_sub, LinearMap.sub_apply]
  exact (J ^ n).sub_mem (hf hx) (hg hx)

theorem smul (hf : Filtered J f) (r : ℚ) : Filtered J (fun y => r • f y) := by
  intro n x hx
  rw [extend_smul, LinearMap.smul_apply]
  exact ideal_smul (hf hx) _

theorem sum {ι : Type*} {s : Finset ι} {f : ι → G → A}
    (hf : ∀ i ∈ s, Filtered J (f i)) : Filtered J (fun y => ∑ i ∈ s, f i y) := by
  intro n x hx
  rw [extend_sum]
  exact (J ^ n).sum_mem fun i hi => hf i hi hx

end Filtered

/-- A group-like element modulo the `N`th power of the augmentation ideal. -/
structure GroupLike (N : ℕ) (P : MonoidAlgebra ℚ G) : Prop where
  aug : P - 1 ∈ augmentationIdeal ℚ G
  diag : diagonal G P - left G G P * right G G P ∈ augmentationIdeal ℚ (G × G) ^ N

namespace GroupLike

variable {N : ℕ} {P : MonoidAlgebra ℚ G}

theorem mul_of (hP : GroupLike N P) (a : G) : GroupLike N (of ℚ G a * P) := by
  constructor
  · have h := (augmentationIdeal ℚ G).mul_mem_left (of ℚ G a) hP.aug
    rw [mul_sub, mul_one] at h
    simpa only [sub_add_sub_cancel] using
      (augmentationIdeal ℚ G).add_mem h (of_sub_one_mem_augmentationIdeal ℚ G a)
  · have h := (augmentationIdeal ℚ (G × G) ^ N).mul_mem_left (of ℚ (G × G) (a, a)) hP.diag
    have hd : diagonal G (of ℚ G a) = of ℚ (G × G) (a, a) := by rw [diagonal, induced_of]; rfl
    rw [map_mul, map_mul, map_mul, hd, mul_assoc (left G G _),
      (commute_left_right P (of ℚ G a)).left_comm, ← mul_assoc, left_right_of, ← mul_sub]
    exact h

theorem eval_one (hP : GroupLike N P) :
    extend ℚ (fun _ : G => (1 : A)) P = 1 := by
  have h := Filtered.one (G := G) (J := (⊥ : Ideal A))
    (show P - 1 ∈ augmentationIdeal ℚ G ^ 1 by rw [Submodule.pow_one]; exact hP.aug)
  rwa [Submodule.pow_one, Submodule.mem_bot, map_sub, extend_one, sub_eq_zero] at h

theorem eval_mul (hP : GroupLike N P) (hJ : J ^ N = ⊥) {f g : G → A}
    (hf : Filtered J f) (hg : Filtered J g) :
    extend ℚ (fun y => f y * g y) P = extend ℚ f P * extend ℚ g P := by
  have h := (hf.pair hg).vanishes hJ hP.diag
  rwa [map_sub, extend_diagonal, extend_pair, sub_eq_zero] at h

theorem eval_pow (hP : GroupLike N P) (hJ : J ^ N = ⊥) {f : G → A}
    (hf : Filtered J f) (n : ℕ) :
    extend ℚ (fun y => f y ^ n) P = extend ℚ f P ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact hP.eval_one
  | succ n ih => simp only [pow_succ, hP.eval_mul hJ (hf.pow n) hf, ih]

end GroupLike

end

end DimTor.Grp.Bound
