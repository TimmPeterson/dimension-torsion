import DimTor.Lie.nTor.WordLength
import DimTor.Grp.Naturality
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Truncated noncommutative polynomials for the Magnus representation -/

namespace DimTor.Grp.pTor.TruncatedAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters

variable (R X : Type*) [CommRing R]

theorem mem_lengthAtLeast_zero (P : Algebra R X) : P ∈ lengthAtLeast 0 :=
  (mem_lengthAtLeast 0 P).mpr fun _ _ => Nat.zero_le _

/-- The word-length filtration consists of two-sided ideals. -/
def degreeIdeal (n : ℕ) : Ideal (Algebra R X) where
  carrier := (lengthAtLeast (R := R) (X := X) n : Set (Algebra R X))
  zero_mem' := (lengthAtLeast n).zero_mem
  add_mem' := (lengthAtLeast n).add_mem
  smul_mem' P Q hQ := by
    simpa only [Nat.zero_add] using mul_mem_lengthAtLeast (mem_lengthAtLeast_zero R X P) hQ

instance degreeIdeal_isTwoSided (n : ℕ) : (degreeIdeal R X n).IsTwoSided where
  mul_mem_of_left Q hP := by
    simpa only [Nat.add_zero] using mul_mem_lengthAtLeast hP (mem_lengthAtLeast_zero R X Q)

theorem degreeIdeal_antitone : Antitone (degreeIdeal R X) :=
  fun _ _ h => lengthAtLeast_anti h

theorem pow_mem_degreeIdeal {P : Algebra R X} (hP : P ∈ degreeIdeal R X 1) (n : ℕ) :
    P ^ n ∈ degreeIdeal R X n := by
  induction n with
  | zero => exact mem_lengthAtLeast_zero R X _
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_lengthAtLeast ih hP

theorem degreeIdeal_pow_le (n : ℕ) : degreeIdeal R X 1 ^ n ≤ degreeIdeal R X n := by
  induction n with
  | zero => exact fun _ _ => mem_lengthAtLeast_zero R X _
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]
    apply Ideal.mul_le.mpr
    intro P hP Q hQ
    simpa only [Nat.add_comm 1 n] using mul_mem_lengthAtLeast hP (ih hQ)

abbrev Ring (c : ℕ) := Algebra R X ⧸ degreeIdeal R X (c + 1)

def quotientMap (c : ℕ) : Algebra R X →+* Ring R X c := Ideal.Quotient.mk _

def positiveIdeal (c : ℕ) : Ideal (Ring R X c) := (degreeIdeal R X 1).map (quotientMap R X c)

instance positiveIdeal_isTwoSided (c : ℕ) : (positiveIdeal R X c).IsTwoSided := by
  letI : RingHomSurjective (quotientMap R X c) := ⟨Ideal.Quotient.mk_surjective⟩
  exact inferInstanceAs ((degreeIdeal R X 1).map (quotientMap R X c)).IsTwoSided

theorem positiveIdeal_pow_eq_bot (c : ℕ) : positiveIdeal R X c ^ (c + 1) = ⊥ := by
  rw [positiveIdeal, ← ideal_map_pow_of_surjective (quotientMap R X c)
    Ideal.Quotient.mk_surjective (degreeIdeal R X 1) (c + 1)]
  apply le_antisymm _ bot_le
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (quotientMap R X c) Ideal.Quotient.mk_surjective).mp hP
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (degreeIdeal_pow_le R X (c + 1) hQ)

theorem generator_nilpotent (c : ℕ) (x : X) :
    IsNilpotent (quotientMap R X c (generator x)) := by
  refine ⟨c + 1, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (pow_mem_degreeIdeal R X (DimTor.Lie.nTor.WordLength.generator_mem x) (c + 1))

def generatorUnit (c : ℕ) (x : X) : (Ring R X c)ˣ :=
  (generator_nilpotent R X c x).isUnit_one_add.unit

@[simp]
theorem coe_generatorUnit (c : ℕ) (x : X) :
    (generatorUnit R X c x : Ring R X c) = 1 + quotientMap R X c (generator x) :=
  IsUnit.unit_spec _

/-- A coefficient of degree at most the truncation order is well-defined on the quotient. -/
def coefficient (c : ℕ) (xs : FreeMonoid X) (hxs : xs.toList.length ≤ c) :
    Ring R X c →ₗ[R] R :=
  ((degreeIdeal R X (c + 1)).restrictScalars R).liftQ (Finsupp.lapply xs) (by
    intro P hP
    exact DimTor.Lie.nTor.WordLength.coefficient_zero hP xs (by omega))

@[simp]
theorem coefficient_quotientMap (c : ℕ) (xs : FreeMonoid X) (hxs : xs.toList.length ≤ c)
    (P : Algebra R X) : coefficient R X c xs hxs (quotientMap R X c P) = P xs := rfl

theorem quotientMap_ne_zero_of_coefficient (c : ℕ) (P : Algebra R X)
    (xs : FreeMonoid X) (hxs : xs.toList.length ≤ c) (hP : P xs ≠ 0) :
    quotientMap R X c P ≠ 0 := by
  intro h
  apply hP
  have he := congrArg (coefficient R X c xs hxs) h
  simpa only [coefficient_quotientMap, map_zero] using he

end

end DimTor.Grp.pTor.TruncatedAlgebra
