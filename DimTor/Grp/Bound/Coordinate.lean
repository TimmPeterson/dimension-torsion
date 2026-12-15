import DimTor.Grp.Bound.Quotient

/-! # Integral polynomial coordinates and their rational extensions -/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of)

/-- An integral polynomial function of degree at most `w`, vanishing at the identity. -/
structure Coordinate (G : Type*) [Group G] (w : ℕ) where
  eval : MonoidAlgebra ℤ G →ₗ[ℤ] ℤ
  one : eval 1 = 0
  vanish : ∀ ⦃x⦄, x ∈ augmentationIdeal ℤ G ^ (w + 1) → eval x = 0

namespace Coordinate

variable {G : Type*} [Group G] {w N : ℕ} (c : Coordinate G w)

def val (g : G) : ℤ := c.eval (of ℤ G g)

@[simp] theorem val_one : c.val 1 = 0 := by rw [val, map_one, c.one]

theorem val_central {g : G} (hg : g ∈ lowerCentralSeries G w) : c.val g = 0 := by
  have h := c.vanish ((mem_dimensionSubgroup ℤ G).mp
    (lowerCentralSeries_le_dimensionSubgroup (R := ℤ) w hg))
  rwa [map_sub, c.one, sub_zero] at h

/-- On the `w`th lower central term a degree-`w` coordinate is additive. -/
theorem val_mul (hw : 0 < w) {g h : G} (hg : g ∈ lowerCentralSeries G (w - 1))
    (hh : h ∈ lowerCentralSeries G (w - 1)) : c.val (g * h) = c.val g + c.val h := by
  have aux {a : G} (ha : a ∈ lowerCentralSeries G (w - 1)) :
      of ℤ G a - 1 ∈ augmentationIdeal ℤ G ^ w := by
    simpa only [Nat.sub_add_cancel hw] using (mem_dimensionSubgroup ℤ G).mp
      (lowerCentralSeries_le_dimensionSubgroup (R := ℤ) (w - 1) ha)
  have he := c.vanish ((augmentationIdeal ℤ G).pow_le_pow_right (by omega : w + 1 ≤ w + w)
    (ideal_mul_pow (aux hg) (aux hh)))
  rw [sub_mul, one_mul, mul_sub, mul_one, map_sub, map_sub, map_sub, c.one, sub_zero,
    sub_eq_zero, sub_eq_iff_eq_add, add_comm] at he
  unfold val
  rw [map_mul]
  exact he

theorem val_zpow (hw : 0 < w) {g : G} (hg : g ∈ lowerCentralSeries G (w - 1)) (k : ℤ) :
    c.val (g ^ k) = k * c.val g := by
  let f : lowerCentralSeries G (w - 1) →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (c.val x.val)
      map_one' := congrArg Multiplicative.ofAdd c.val_one
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (c.val_mul hw x.property y.property) }
  apply Multiplicative.ofAdd.injective
  change f ((⟨g, hg⟩ : lowerCentralSeries G (w - 1)) ^ k) = _
  rw [map_zpow, ← smul_eq_mul, ofAdd_zsmul]
  rfl

def rat : MonoidAlgebra ℚ G →ₗ[ℚ] ℚ := extend ℚ (fun g => (c.val g : ℚ))

@[simp] theorem rat_of (g : G) : c.rat (of ℚ G g) = (c.val g : ℚ) := extend_of _ _

@[simp] theorem rat_one : c.rat 1 = 0 := by
  rw [← map_one (of ℚ G), rat_of, val_one, Int.cast_zero]

set_option backward.isDefEq.respectTransparency false in
theorem rat_int (x : MonoidAlgebra ℤ G) : c.rat (ratMap G x) = (c.eval x : ℚ) := by
  induction x using MonoidAlgebra.induction_on with
  | hM g => rw [ratMap_of, rat_of, val]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, Int.cast_add]
  | hsmul r x hx =>
    rw [map_zsmul, map_zsmul, hx, map_smul, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]

theorem rat_vanish {x : MonoidAlgebra ℚ G}
    (hx : x ∈ augmentationIdeal ℚ G ^ (w + 1)) : c.rat x = 0 := by
  refine rat_induction (C := fun z => c.rat z = 0) hx ?_ ?_ ?_
  · intro y hy
    rw [rat_int, c.vanish hy, Int.cast_zero]
  · intro u v hu hv
    rw [map_add, hu, hv, add_zero]
  · intro r u hu
    rw [map_smul, hu, smul_zero]

theorem congr (hw : w < N) {x y : MonoidAlgebra ℚ G} (h : red G N x = red G N y) :
    c.rat x = c.rat y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact c.rat_vanish ((augmentationIdeal ℚ G).pow_le_pow_right hw ((red_eq G N).mp h))

theorem integral (hw : w < N) {x : MonoidAlgebra ℚ G} (hx : IntegralMod N x) :
    ∃ k : ℤ, c.rat x = (k : ℚ) := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨c.eval y, (c.congr hw (y := ratMap G y) hy).trans (c.rat_int _)⟩

theorem dvd (hw : w < N) {g : G} {k : ℕ} {y : MonoidAlgebra ℤ G}
    (hy : rho G N g - 1 = k • toCut G N y) : (k : ℤ) ∣ c.val g := by
  have he : red G N (of ℚ G g - 1) = red G N (k • ratMap G y) := by
    rw [map_sub, red_of, map_one, map_nsmul, red_ratMap, hy]
  have h := c.congr hw he
  rw [map_sub, rat_of, rat_one, sub_zero, map_nsmul, rat_int, nsmul_eq_mul] at h
  exact ⟨c.eval y, by exact_mod_cast h⟩

variable {A : Type*} [Ring A] [Algebra ℚ A] {J : Ideal A} {v : A}

theorem extend_mul (v : A) (P : MonoidAlgebra ℚ G) :
    extend ℚ (fun g => (c.val g : ℚ) • v) P = c.rat P • v := by
  induction P using MonoidAlgebra.induction_on with
  | hM g => rw [extend_of, rat_of]
  | hadd x y hx hy => rw [map_add, hx, hy, map_add, add_smul]
  | hsmul r x hx => rw [map_smul, hx, map_smul, smul_assoc]

/-- Multiplying a scalar polynomial by an element of sufficiently high order
makes the resulting test filtration-preserving. -/
theorem filtered (hv : v ∈ J ^ w) : Filtered J (fun g => (c.val g : ℚ) • v) := by
  intro n x hx
  rw [extend_mul]
  rcases le_or_gt n w with h | h
  · exact ideal_smul (J.pow_le_pow_right h hv) _
  · rw [c.rat_vanish ((augmentationIdeal ℚ G).pow_le_pow_right h hx), zero_smul]
    exact (J ^ n).zero_mem

end Coordinate

end

end DimTor.Grp.Bound
