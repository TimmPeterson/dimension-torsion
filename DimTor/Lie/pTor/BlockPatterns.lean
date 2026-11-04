import DimTor.Lie.pTor.RootTable
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Multiset.Replicate

/-!
# Selecting the contributing lower-block patterns

The detecting character depends on the multiset of lower-block inputs.
Writing this selection as a linear map avoids choosing a representative
of a singleton or repeated pair.
-/

namespace DimTor.Lie.pTor.RootTable

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

variable {κ : ℕ} {R : Type*} [CommRing R]

def selector (s : Multiset (Fin κ)) : (Column (Fin κ) → R) →ₗ[R] R :=
  (if s = 0 then LinearMap.proj .top else 0) +
    (∑ r : Fin κ, if s = {r} then LinearMap.proj (.one r) else 0) +
    (∑ r : Fin κ, if s = Multiset.replicate 2 r then LinearMap.proj (.two r) else 0)

theorem selector_apply (s : Multiset (Fin κ)) (f : Column (Fin κ) → R) :
    selector s f = (if s = 0 then f .top else 0) +
      (∑ r : Fin κ, if s = {r} then f (.one r) else 0) +
      (∑ r : Fin κ, if s = Multiset.replicate 2 r then f (.two r) else 0) := by
  simp [selector, DFunLike.ite_apply]

@[simp]
theorem selector_zero (f : Column (Fin κ) → R) : selector 0 f = f .top := by
  rw [selector_apply]
  simp

@[simp]
theorem selector_singleton (r : Fin κ) (f : Column (Fin κ) → R) :
    selector {r} f = f (.one r) := by
  rw [selector_apply]
  simp

@[simp]
theorem selector_pair (r : Fin κ) (f : Column (Fin κ) → R) :
    selector (Multiset.replicate 2 r) f = f (.two r) := by
  rw [selector_apply]
  have hne (a : Fin κ) : Multiset.replicate 2 r ≠ ({a} : Multiset (Fin κ)) := by
    intro h
    have hc := congrArg Multiset.card h
    simp at hc
  simp only [hne, if_false, Finset.sum_const_zero,
    Multiset.replicate_right_inj (by decide : 2 ≠ 0)]
  simp

theorem cons_eq_singleton (r a : Fin κ) (s : Multiset (Fin κ)) :
    r ::ₘ s = {a} ↔ r = a ∧ s = 0 := by
  constructor
  · intro h
    have hr : r = a := by
      have hm : r ∈ ({a} : Multiset (Fin κ)) := h ▸ Multiset.mem_cons_self r s
      simpa using hm
    subst r
    exact ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem cons_eq_pair (r a : Fin κ) (s : Multiset (Fin κ)) :
    r ::ₘ s = Multiset.replicate 2 a ↔ r = a ∧ s = {a} := by
  constructor
  · intro h
    have hr : r = a := by
      have hm : r ∈ Multiset.replicate 2 a := h ▸ Multiset.mem_cons_self r s
      exact Multiset.eq_of_mem_replicate hm
    subst r
    exact ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The zero-marked part of the character, for each lower-block multiset. -/
def oldProbe (p : R) (q : Option (Fin κ) → R) (s : Multiset (Fin κ)) : R :=
  selector s (fun c => match c with
    | .top => q none
    | .one r => p ^ depth r * q (some r)
    | .two r => p ^ (2 * depth r) * q (some r)
    | .other => 0)

def oldProbeLinear (p : R) (s : Multiset (Fin κ)) : (Option (Fin κ) → R) →ₗ[R] R :=
  (selector s).comp (LinearMap.pi (fun c => match c with
    | .top => LinearMap.proj none
    | .one r => p ^ depth r • LinearMap.proj (some r)
    | .two r => p ^ (2 * depth r) • LinearMap.proj (some r)
    | .other => 0))

@[simp]
theorem oldProbeLinear_apply (p : R) (s : Multiset (Fin κ)) (q : Option (Fin κ) → R) :
    oldProbeLinear p s q = oldProbe p q s := by
  change selector s _ = selector s _
  congr 1
  funext c
  cases c <;> rfl

theorem oldProbe_cons (p : R) (q : Option (Fin κ) → R)
    (r : Fin κ) (s : Multiset (Fin κ)) :
    oldProbe p q (r ::ₘ s) =
      (if s = 0 then p ^ depth r * q (some r) else 0) +
        (if s = {r} then p ^ (2 * depth r) * q (some r) else 0) := by
  simp only [oldProbe, selector_apply, Multiset.cons_ne_zero, if_false, zero_add,
    cons_eq_singleton, cons_eq_pair]
  simp only [ite_and]
  simp

theorem top_oldProbe (p : R) (q : Option (Fin κ) → R)
    (s : Multiset (Fin κ)) :
    p ^ (3 * κ + 1) * oldProbe p q s = selector s (topValue p q) := by
  rw [oldProbe, ← smul_eq_mul, ← map_smul]
  congr 1
  funext c
  cases c <;> simp [topValue, pow_add, mul_assoc]

theorem lower_oldProbe (p : R) (q : Option (Fin κ) → R)
    (r : Fin κ) (s : Multiset (Fin κ)) :
    p ^ (3 * κ + 1 - 2 * depth r) * oldProbe p q (r ::ₘ s) =
      selector s (lowerValue p q r) := by
  have hr := depth_le r
  rw [oldProbe_cons, selector_apply]
  simp only [lowerValue, ite_self, Finset.sum_const_zero, add_zero]
  have hsum : (∑ a : Fin κ, if s = {a} then
      (if a = r then p ^ (3 * κ + 1) * q (some r) else 0) else 0) =
      if s = {r} then p ^ (3 * κ + 1) * q (some r) else 0 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro a _ har
      simp [har]
    · simp
  rw [hsum, mul_add]
  congr 1
  · split_ifs <;> try simp only [mul_zero]
    rw [← mul_assoc, ← pow_add]
    rw [show 3 * κ + 1 - 2 * depth r + depth r = 3 * κ + 1 - depth r by omega]
  · split_ifs <;> try simp only [mul_zero]
    rw [← mul_assoc, ← pow_add]
    rw [show 3 * κ + 1 - 2 * depth r + 2 * depth r = 3 * κ + 1 by omega]

/-- Any period common to all table columns survives selection. -/
theorem selector_annihilated (s : Multiset (Fin κ)) (a : R)
    (f : Column (Fin κ) → R) (h : ∀ c, a * f c = 0) :
    a * selector s f = 0 := by
  rw [← smul_eq_mul, ← map_smul]
  have hf : a • f = 0 := by ext c; exact h c
  rw [hf, map_zero]

/-- A lower input in the column imposes its own root period. -/
theorem selector_column_period (p : R) (s : Multiset (Fin κ)) (r : Fin κ)
    (hr : r ∈ s) (f : Column (Fin κ) → R)
    (hf : ∀ c, p ^ columnPeriod c * f c = 0) :
    p ^ (3 * κ + 1 - 2 * depth r) * selector s f = 0 := by
  rw [selector_apply, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hs : s ≠ 0 := by rintro rfl; simp at hr
  rw [if_neg hs, mul_zero]
  have h₁ : ∀ a : Fin κ,
      p ^ (3 * κ + 1 - 2 * depth r) * (if s = {a} then f (.one a) else 0) = 0 := by
    intro a
    split_ifs with h
    · have hra : r = a := by simpa [h] using hr
      subst a
      exact hf (.one r)
    · exact mul_zero _
  have h₂ : ∀ a : Fin κ,
      p ^ (3 * κ + 1 - 2 * depth r) *
        (if s = Multiset.replicate 2 a then f (.two a) else 0) = 0 := by
    intro a
    split_ifs with h
    · have hra : r = a := Multiset.eq_of_mem_replicate (h ▸ hr)
      subst a
      exact hf (.two r)
    · exact mul_zero _
  simp only [h₁, h₂, Finset.sum_const_zero, add_zero]

end

end DimTor.Lie.pTor.RootTable
