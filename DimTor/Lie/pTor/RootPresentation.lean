import DimTor.Lie.pTor.RootTable
import DimTor.Lie.pTor.Seed.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The finite root presentation and its characters

This is the additive presentation (24). The root table gives a character
on its quotient whenever the seed contraction is a multiple of `p`.
-/

namespace DimTor.Lie.pTor.RootPresentation

noncomputable section

open scoped BigOperators
open RootTable

set_option backward.isDefEq.respectTransparency false

universe u v

variable {X : Type u} [Fintype X] [DecidableEq X] {κ : ℕ}

/-- Alpha generators in all blocks, followed by the lower root generators. -/
abbrev Generator (X : Type u) (κ : ℕ) :=
  (Option (Fin κ) × X) ⊕ (Fin κ × X)

abbrev Free (X : Type u) (κ : ℕ) := Generator X κ →₀ ℤ

def alpha (b : Option (Fin κ)) (i : X) : Free X κ := Finsupp.single (.inl (b, i)) 1

def rho (r : Fin κ) (i : X) : Free X κ := Finsupp.single (.inr (r, i)) 1

def periodRelation (p : ℕ) (j : Generator X κ) : Free X κ :=
  (p : ℤ) ^ (3 * κ + 1) • Finsupp.single j 1

def mixedRelation (p : ℕ) (r : Fin κ) (i : X) : Free X κ :=
  (p : ℤ) ^ κ • alpha (some r) i -
    (p : ℤ) ^ (κ - depth r) • alpha none i -
    (p : ℤ) ^ (3 * κ + 1 - 2 * depth r) • rho r i

def topRelation (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) (d : X →₀ ℕ) : Free X κ :=
  (∑ i : X, ((p : ℤ) ^ κ * ((C none).row i).coeff d) • alpha none i) -
    ∑ r : Fin κ, ∑ i : X,
      ((p : ℤ) ^ (κ + depth r) * ((C (some r)).row i).coeff d) • alpha (some r) i

def relations (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) : Submodule ℤ (Free X κ) :=
  Submodule.span ℤ (Set.range (periodRelation (X := X) (κ := κ) p) ∪
    Set.range (fun ri : Fin κ × X => mixedRelation p ri.1 ri.2) ∪
    Set.range (topRelation p C))

abbrev Group (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) :=
  Free X κ ⧸ relations p C

variable {R : Type v} [CommRing R]

def generatorValue (p : R) (q : X → Option (Fin κ) → R) (c : Column (Fin κ)) :
    Generator X κ → R
  | .inl (none, i) => topValue p (q i) c
  | .inl (some r, i) => lowerValue p (q i) r c
  | .inr (r, i) => rootValue p (q i) r c

def freeCharacter (p : R) (q : X → Option (Fin κ) → R) (c : Column (Fin κ)) :
    Free X κ →ₗ[ℤ] R :=
  Finsupp.linearCombination ℤ (generatorValue p q c)

omit [Fintype X] [DecidableEq X] in
@[simp]
theorem freeCharacter_alpha_top (p : R) (q : X → Option (Fin κ) → R)
    (c : Column (Fin κ)) (i : X) :
    freeCharacter p q c (alpha none i) = topValue p (q i) c := by
  simp [freeCharacter, alpha, generatorValue]

omit [Fintype X] [DecidableEq X] in
@[simp]
theorem freeCharacter_alpha_lower (p : R) (q : X → Option (Fin κ) → R)
    (c : Column (Fin κ)) (r : Fin κ) (i : X) :
    freeCharacter p q c (alpha (some r) i) = lowerValue p (q i) r c := by
  simp [freeCharacter, alpha, generatorValue]

omit [Fintype X] [DecidableEq X] in
@[simp]
theorem freeCharacter_rho (p : R) (q : X → Option (Fin κ) → R)
    (c : Column (Fin κ)) (r : Fin κ) (i : X) :
    freeCharacter p q c (rho r i) = rootValue p (q i) r c := by
  simp [freeCharacter, rho, generatorValue]

omit [Fintype X] [DecidableEq X] in
theorem freeCharacter_period (p : ℕ) (hp : (p : R) ^ (4 * κ + 2) = 0)
    (q : X → Option (Fin κ) → R) (c : Column (Fin κ)) (j : Generator X κ) :
    freeCharacter (p : R) q c (periodRelation p j) = 0 := by
  simp only [periodRelation, freeCharacter, map_smul, Finsupp.linearCombination_single,
    one_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
  rcases j with ⟨b, i⟩ | ⟨r, i⟩
  · cases b with
    | none => exact top_generator_period (p : R) hp (q i) c
    | some r => exact lower_generator_period (p : R) hp (q i) r c
  · exact root_generator_period (p : R) hp (q i) r c

omit [Fintype X] [DecidableEq X] in
theorem freeCharacter_mixed (p : ℕ) (hp : (p : R) ^ (4 * κ + 2) = 0)
    (q : X → Option (Fin κ) → R) (c : Column (Fin κ)) (r : Fin κ) (i : X) :
    freeCharacter (p : R) q c (mixedRelation p r i) = 0 := by
  simp only [mixedRelation, map_sub, map_smul, freeCharacter_alpha_top,
    freeCharacter_alpha_lower, freeCharacter_rho, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
  rw [mixed_relation (p : R) hp (q i) r c, sub_self]

omit [Fintype X] [DecidableEq X] in
theorem freeCharacter_column_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : X → Option (Fin κ) → R) (c : Column (Fin κ)) (x : Free X κ) :
    p ^ columnPeriod c * freeCharacter p q c x = 0 := by
  have hj (j : Generator X κ) : p ^ columnPeriod c * generatorValue p q c j = 0 := by
    rcases j with ⟨b, i⟩ | ⟨r, i⟩
    · cases b with
      | none => exact top_column_period p hp (q i) c
      | some r => exact lower_column_period p hp (q i) r c
    · exact root_column_period p hp (q i) r c
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, hx, hy, add_zero]
  | single j a =>
      simp only [freeCharacter, Finsupp.linearCombination_single, zsmul_eq_mul]
      rw [mul_left_comm, hj, mul_zero]

omit [Fintype X] [DecidableEq X] in
theorem freeCharacter_generator_period (p : R) (hp : p ^ (4 * κ + 2) = 0)
    (q : X → Option (Fin κ) → R) (c : Column (Fin κ)) (x : Free X κ) :
    p ^ (3 * κ + 1) * freeCharacter p q c x = 0 := by
  have hj (j : Generator X κ) : p ^ (3 * κ + 1) * generatorValue p q c j = 0 := by
    rcases j with ⟨b, i⟩ | ⟨r, i⟩
    · cases b with
      | none => exact top_generator_period p hp (q i) c
      | some r => exact lower_generator_period p hp (q i) r c
    · exact root_generator_period p hp (q i) r c
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, hx, hy, add_zero]
  | single j a =>
      simp only [freeCharacter, Finsupp.linearCombination_single, zsmul_eq_mul]
      rw [mul_left_comm, hj, mul_zero]

theorem freeCharacter_top (p : ℕ) (hp : (p : R) ^ (4 * κ + 2) = 0)
    (C : Option (Fin κ) → Seed.WedgePair X) (q : X → Option (Fin κ) → R)
    (d : X →₀ ℕ) (z : R)
    (hq : (∑ i : X, (↑(((C none).row i).coeff d) : R) * q i none) -
      ∑ r : Fin κ, ∑ i : X, (↑(((C (some r)).row i).coeff d) : R) * q i (some r) = (p : R) * z)
    (c : Column (Fin κ)) :
    freeCharacter (p : R) q c (topRelation p C d) = 0 := by
  simp only [topRelation, map_sub, map_sum, map_smul, freeCharacter_alpha_top,
    freeCharacter_alpha_lower, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact top_relation (p : R) hp q _ _ z hq c

theorem relations_le_ker (p : ℕ) (hp : (p : R) ^ (4 * κ + 2) = 0)
    (C : Option (Fin κ) → Seed.WedgePair X) (q : X → Option (Fin κ) → R)
    (hq : ∀ d : X →₀ ℕ, ∃ z : R,
      (∑ i : X, (↑(((C none).row i).coeff d) : R) * q i none) -
        ∑ r : Fin κ, ∑ i : X, (↑(((C (some r)).row i).coeff d) : R) * q i (some r) = (p : R) * z)
    (c : Column (Fin κ)) :
    relations p C ≤ LinearMap.ker (freeCharacter (p : R) q c) := by
  rw [relations, Submodule.span_le]
  rintro x ((⟨j, rfl⟩ | ⟨⟨r, i⟩, rfl⟩) | ⟨d, rfl⟩)
  · exact freeCharacter_period p hp q c j
  · exact freeCharacter_mixed p hp q c r i
  · obtain ⟨z, hz⟩ := hq d
    exact freeCharacter_top p hp C q d z hz c

/-- A character of the actual quotient, with every additive relation checked. -/
def character (p : ℕ) (hp : (p : R) ^ (4 * κ + 2) = 0)
    (C : Option (Fin κ) → Seed.WedgePair X) (q : X → Option (Fin κ) → R)
    (hq : ∀ d : X →₀ ℕ, ∃ z : R,
      (∑ i : X, (↑(((C none).row i).coeff d) : R) * q i none) -
        ∑ r : Fin κ, ∑ i : X, (↑(((C (some r)).row i).coeff d) : R) * q i (some r) = (p : R) * z)
    (c : Column (Fin κ)) : Group p C →ₗ[ℤ] R :=
  (relations p C).liftQ (freeCharacter (p : R) q c) (relations_le_ker p hp C q hq c)

@[simp]
theorem character_mk (p : ℕ) (hp : (p : R) ^ (4 * κ + 2) = 0)
    (C : Option (Fin κ) → Seed.WedgePair X) (q : X → Option (Fin κ) → R)
    (hq : ∀ d : X →₀ ℕ, ∃ z : R,
      (∑ i : X, (↑(((C none).row i).coeff d) : R) * q i none) -
        ∑ r : Fin κ, ∑ i : X, (↑(((C (some r)).row i).coeff d) : R) * q i (some r) = (p : R) * z)
    (c : Column (Fin κ)) (x : Free X κ) :
    character p hp C q hq c ((relations p C).mkQ x) = freeCharacter (p : R) q c x := rfl

end

end DimTor.Lie.pTor.RootPresentation
