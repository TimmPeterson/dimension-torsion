import DimTor.Grp.Bound.Series

/-! # The rational group ring modulo an augmentation power -/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of)

variable (G : Type*) [Group G] (N : ℕ)

/-- The rational group ring truncated to degrees strictly below `N`. -/
abbrev Cut := MonoidAlgebra ℚ G ⧸ (augmentationIdeal ℚ G ^ N)

/-- Reduction modulo the `N`th augmentation power. -/
def red : MonoidAlgebra ℚ G →ₐ[ℚ] Cut G N := Ideal.Quotient.mkₐ _ _

/-- The canonical representation of `G` in the truncated ring. -/
def rho : G →* Cut G N := (red G N).toMonoidHom.comp (of ℚ G)

/-- The composite from the integral group ring into the truncated rational ring. -/
def toCut : MonoidAlgebra ℤ G →+* Cut G N := (red G N).toRingHom.comp (ratMap G)

/-- The nilpotent ideal of terms of positive degree. -/
def pos : Ideal (Cut G N) := (augmentationIdeal ℚ G).map (red G N).toRingHom

instance pos_twoSided : (pos G N).IsTwoSided := by
  letI : RingHomSurjective (red G N).toRingHom := ⟨Ideal.Quotient.mk_surjective⟩
  exact inferInstanceAs ((augmentationIdeal ℚ G).map (red G N).toRingHom).IsTwoSided

theorem red_eq {x y : MonoidAlgebra ℚ G} :
    red G N x = red G N y ↔ x - y ∈ augmentationIdeal ℚ G ^ N := Ideal.Quotient.eq

theorem red_zero {x : MonoidAlgebra ℚ G} :
    red G N x = 0 ↔ x ∈ augmentationIdeal ℚ G ^ N := Ideal.Quotient.eq_zero_iff_mem

@[simp]
theorem red_of (g : G) : red G N (of ℚ G g) = rho G N g := rfl

@[simp]
theorem toCut_of (g : G) : toCut G N (of ℤ G g) = rho G N g := by
  change red G N (ratMap G (of ℤ G g)) = _
  rw [ratMap_of, red_of]

theorem red_ratMap (x : MonoidAlgebra ℤ G) : red G N (ratMap G x) = toCut G N x := rfl

theorem red_mem {k : ℕ} {x : MonoidAlgebra ℚ G} (hx : x ∈ augmentationIdeal ℚ G ^ k) :
    red G N x ∈ pos G N ^ k :=
  ideal_pow_le_comap (red G N).toRingHom _ (pos G N) Ideal.le_comap_map k hx

theorem toCut_mem {k : ℕ} {x : MonoidAlgebra ℤ G} (hx : x ∈ augmentationIdeal ℤ G ^ k) :
    toCut G N x ∈ pos G N ^ k :=
  red_mem G N (ratMap_mem hx)

theorem pos_pow : pos G N ^ N = ⊥ := by
  rw [pos, ← ideal_map_pow_of_surjective (red G N).toRingHom Ideal.Quotient.mk_surjective]
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (red G N).toRingHom Ideal.Quotient.mk_surjective).mp hx
  exact (red_zero G N).mpr hy

theorem rho_sub_one (g : G) : rho G N g - 1 ∈ pos G N := by
  rw [← red_of, ← map_one (red G N), ← map_sub]
  exact Ideal.mem_map_of_mem (red G N).toRingHom (of_sub_one_mem_augmentationIdeal _ _ _)

theorem rho_filtered : Filtered (pos G N) (rho G N) :=
  Filtered.hom _ (rho_sub_one G N)

theorem extend_rho : extend ℚ (rho G N) = (red G N).toLinearMap :=
  linear_ext fun _ => by rw [extend_of]; rfl

theorem rho_central {k : ℕ} {g : G} (hg : g ∈ lowerCentralSeries G k) :
    rho G N g - 1 ∈ pos G N ^ (k + 1) :=
  lowerCentralSeries_map_sub_one _ (pos G N) (rho_sub_one G N) k hg

theorem rho_central_eq {d : ℕ} {g : G} (hg : g ∈ lowerCentralSeries G d) :
    rho G (d + 1) g = 1 := by
  have h := rho_central G (d + 1) hg
  rwa [pos_pow, Submodule.mem_bot, sub_eq_zero] at h

/-- Integrality only to the prescribed order, with no restriction on higher coefficients. -/
def IntegralMod {K : Type*} [Group K] (n : ℕ) (x : MonoidAlgebra ℚ K) : Prop :=
  ∃ y : MonoidAlgebra ℤ K, red K n x = toCut K n y

namespace IntegralMod

variable {G N} {x y : MonoidAlgebra ℚ G}

theorem of_int (u : MonoidAlgebra ℤ G) : IntegralMod N (ratMap G u) := ⟨u, rfl⟩

theorem basis (a : G) : IntegralMod N (of ℚ G a) := ⟨of ℤ G a, (toCut_of G N a).symm⟩

theorem zero : IntegralMod N (0 : MonoidAlgebra ℚ G) := ⟨0, by rw [map_zero, map_zero]⟩

theorem one : IntegralMod N (1 : MonoidAlgebra ℚ G) := ⟨1, by rw [map_one, map_one]⟩

theorem add (hx : IntegralMod N x) (hy : IntegralMod N y) : IntegralMod N (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

theorem mul (hx : IntegralMod N x) (hy : IntegralMod N y) : IntegralMod N (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℚ G)
    (h : ∀ i ∈ s, IntegralMod N (f i)) : IntegralMod N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IntegralMod

end

end DimTor.Grp.Bound
