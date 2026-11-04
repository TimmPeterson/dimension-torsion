import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.Ideal.Maps

/-!
# Lie dimension subrings and factors

The dimension filtration is the inverse image of the powers of the augmentation ideal.
Mathlib indexes the lower central series from zero, so its term `n - 1` is `γₙ` for `n > 0`.
The definitions do not require a PBW theorem.
-/

namespace DimTor.Lie

universe u v

variable (R : Type u) (L : Type v)
variable [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A two-sided associative ideal, viewed as an ideal of the commutator Lie algebra. -/
def twoSidedIdealLieIdeal (A : Type*) [Ring A] [Algebra R A]
    (I : Ideal A) [I.IsTwoSided] : LieIdeal R A where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' r x hx := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ hx
  lie_mem {x m} hm := by
    rw [LieRing.of_associative_ring_bracket]
    exact I.sub_mem (I.mul_mem_left x hm) (I.mul_mem_right x hm)

/-- A short name for Mathlib's universal enveloping algebra. -/
abbrev UEA := UniversalEnvelopingAlgebra R L

namespace UEA

/-- The kernel of the canonical augmentation of the universal enveloping algebra. -/
def augmentationIdeal : Ideal (UEA R L) :=
  RingHom.ker (UniversalEnvelopingAlgebra.lift R (0 : L →ₗ⁅R⁆ R)).toRingHom

instance augmentationIdeal_isTwoSided : (augmentationIdeal R L).IsTwoSided :=
  show (RingHom.ker _).IsTwoSided from inferInstance

theorem ι_mem_augmentationIdeal (x : L) :
    UniversalEnvelopingAlgebra.ι R x ∈ augmentationIdeal R L := by
  change UniversalEnvelopingAlgebra.lift R (0 : L →ₗ⁅R⁆ R)
    (UniversalEnvelopingAlgebra.ι R x) = 0
  simp

end UEA

/-- The dimension subring `Dₙ(L)`, with its natural Lie ideal structure. -/
def dimensionSubring (n : ℕ) : LieIdeal R L :=
  LieIdeal.comap (UniversalEnvelopingAlgebra.ι R)
    (twoSidedIdealLieIdeal R (UEA R L) (UEA.augmentationIdeal R L ^ n))

/-- The dimension factor `Dₙ(L)/γₙ(L)` for positive `n`. -/
abbrev dimensionFactor (n : ℕ) :=
  dimensionSubring R L n ⧸
    LieIdeal.comap (dimensionSubring R L n).incl
      (LieModule.lowerCentralSeries R L L (n - 1))

@[simp]
theorem mem_dimensionSubring {n : ℕ} {x : L} :
    x ∈ dimensionSubring R L n ↔
      UniversalEnvelopingAlgebra.ι R x ∈ UEA.augmentationIdeal R L ^ n := Iff.rfl

@[simp]
theorem dimensionSubring_zero : dimensionSubring R L 0 = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_dimensionSubring, Submodule.pow_zero, Ideal.one_eq_top]
  trivial

@[simp]
theorem dimensionSubring_one : dimensionSubring R L 1 = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_dimensionSubring, Submodule.pow_one]
  exact UEA.ι_mem_augmentationIdeal R L x

/-- Dimension subrings form a decreasing filtration. -/
theorem dimensionSubring_antitone : Antitone (dimensionSubring R L) := by
  intro m n h x hx
  exact (UEA.augmentationIdeal R L).pow_le_pow_right h hx

/-- The standard inclusion `γₙ₊₁(L) ≤ Dₙ₊₁(L)`. -/
theorem lowerCentralSeries_le_dimensionSubring (n : ℕ) :
    LieModule.lowerCentralSeries R L L n ≤ dimensionSubring R L (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y hy
    have hx := UEA.ι_mem_augmentationIdeal R L x
    have hy' := ih hy
    change UniversalEnvelopingAlgebra.ι R y ∈ UEA.augmentationIdeal R L ^ (n + 1) at hy'
    rw [mem_dimensionSubring, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    apply (UEA.augmentationIdeal R L ^ (n + 1 + 1)).sub_mem
    · rw [add_comm (n + 1) 1, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hx hy'
    · rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hy' hx

end DimTor.Lie
