import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Maps

/-!
# Group dimension subgroups and factors

The dimension filtration is the multiplicative kernel of the group-ring map
modulo powers of the augmentation ideal. Mathlib's lower central series starts
at zero, so its term `n - 1` is `γₙ` when `n > 0`.
-/

namespace DimTor.Grp

noncomputable section

universe u v

variable (R : Type u) (G : Type v) [CommRing R] [Group G]

/-- The kernel of the augmentation of the group ring. -/
def augmentationIdeal : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (MonoidAlgebra.lift R R G 1).toRingHom

instance augmentationIdeal_isTwoSided : (augmentationIdeal R G).IsTwoSided :=
  show (RingHom.ker _).IsTwoSided from inferInstance

/-- The dimension subgroup `Dₙ(G)` over the coefficient ring `R`. -/
def dimensionSubgroup (n : ℕ) : Subgroup G :=
  ((Ideal.Quotient.mk (augmentationIdeal R G ^ n)).toMonoidHom.comp
    (MonoidAlgebra.of R G)).ker

instance dimensionSubgroup_normal (n : ℕ) : (dimensionSubgroup R G n).Normal :=
  show (MonoidHom.ker _).Normal from inferInstance

/-- The dimension factor `Dₙ(G)/γₙ(G)` for positive `n`. -/
abbrev dimensionFactor (n : ℕ) :=
  dimensionSubgroup R G n ⧸
    (lowerCentralSeries G (n - 1)).comap (dimensionSubgroup R G n).subtype

@[simp]
theorem mem_dimensionSubgroup {n : ℕ} {g : G} :
    g ∈ dimensionSubgroup R G n ↔
      MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G ^ n :=
  Ideal.Quotient.mk_eq_one_iff_sub_mem _

theorem of_sub_one_mem_augmentationIdeal (g : G) :
    MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G := by
  change MonoidAlgebra.lift R R G 1 (MonoidAlgebra.of R G g - 1) = 0
  simp

@[simp]
theorem dimensionSubgroup_zero : dimensionSubgroup R G 0 = ⊤ := by
  apply top_unique
  intro g _
  rw [mem_dimensionSubgroup, Submodule.pow_zero, Ideal.one_eq_top]
  trivial

@[simp]
theorem dimensionSubgroup_one : dimensionSubgroup R G 1 = ⊤ := by
  apply top_unique
  intro g _
  rw [mem_dimensionSubgroup, Submodule.pow_one]
  exact of_sub_one_mem_augmentationIdeal R G g

theorem dimensionSubgroup_antitone : Antitone (dimensionSubgroup R G) := by
  intro m n h g hg
  rw [mem_dimensionSubgroup] at hg ⊢
  exact (augmentationIdeal R G).pow_le_pow_right h hg

end

end DimTor.Grp
