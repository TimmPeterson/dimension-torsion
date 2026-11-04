import DimTor.Lie.pTor.RootPresentation

/-!
# The two-marked-input identity

The lower part of the root witness is rewritten using the mixed relations.
The result has two marked inputs, plus a remainder cancelled by the top
relations. This calculation applies to any bilinear evaluation with a fixed
symmetric context.
-/

namespace DimTor.Lie.pTor

universe u v w

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

set_option backward.isDefEq.respectTransparency false

theorem bilinear_root_identity (T : M →ₗ[R] M →ₗ[R] N) (a b d e : R)
    (hbd : b = e * d) (u v x y α β ρ σ : M)
    (hα : d • u = α) (hβ : d • v = β)
    (hρ : a • u - b • x = d • ρ) (hσ : a • v - b • y = d • σ) :
    a • (T u v - T v u) - b • ((T u y - T y u) + (T x v - T v x)) =
      (T ρ β - T σ α) - e • (T α y - T β x) := by
  have h₁ : a • T u v - b • T x v = T ρ β := by
    calc
      _ = T (a • u - b • x) v := by simp
      _ = T (d • ρ) v := by rw [hρ]
      _ = T ρ (d • v) := by simp
      _ = _ := by rw [hβ]
  have h₂ : a • T v u - b • T y u = T σ α := by
    calc
      _ = T (a • v - b • y) u := by simp
      _ = T (d • σ) u := by rw [hσ]
      _ = T σ (d • u) := by simp
      _ = _ := by rw [hα]
  have h₃ : b • T u y = e • T α y := by rw [hbd, mul_smul, ← hα]; simp
  have h₄ : b • T v x = e • T β x := by rw [hbd, mul_smul, ← hβ]; simp
  calc
    _ = (a • T u v - b • T x v) - (a • T v u - b • T y u) -
        (b • T u y - b • T v x) := by module
    _ = _ := by rw [h₁, h₂, h₃, h₄, smul_sub]

/-- The lower summand of the root witness, with the exponents of Section 7. -/
theorem prime_power_bilinear_root_identity {M N : Type*}
    [AddCommGroup M] [AddCommGroup N]
    (T : M →ₗ[ℤ] M →ₗ[ℤ] N) (p κ r : ℕ) (hr : r ≤ κ)
    (u v x y α β αT βT ρ σ : M)
    (hα : (p : ℤ) ^ (3 * κ + 1 - 2 * r) • u = α)
    (hβ : (p : ℤ) ^ (3 * κ + 1 - 2 * r) • v = β)
    (hαT : (p : ℤ) ^ (3 * κ + 1) • x = αT)
    (hβT : (p : ℤ) ^ (3 * κ + 1) • y = βT)
    (hρ : (p : ℤ) ^ κ • α - (p : ℤ) ^ (κ - r) • αT =
      (p : ℤ) ^ (3 * κ + 1 - 2 * r) • ρ)
    (hσ : (p : ℤ) ^ κ • β - (p : ℤ) ^ (κ - r) • βT =
      (p : ℤ) ^ (3 * κ + 1 - 2 * r) • σ) :
    (p : ℤ) ^ (4 * κ + 1 - 2 * r) • (T u v - T v u) -
      (p : ℤ) ^ (4 * κ + 1 - r) • ((T u y - T y u) + (T x v - T v x)) =
        (T ρ β - T σ α) - (p : ℤ) ^ (κ + r) • (T α y - T β x) := by
  have ha : (p : ℤ) ^ (4 * κ + 1 - 2 * r) =
      (p : ℤ) ^ κ * (p : ℤ) ^ (3 * κ + 1 - 2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hb : (p : ℤ) ^ (4 * κ + 1 - r) =
      (p : ℤ) ^ (κ - r) * (p : ℤ) ^ (3 * κ + 1) := by
    rw [← pow_add]
    congr 1
    omega
  refine bilinear_root_identity T _ _ _ _ ?_ u v x y α β ρ σ hα hβ ?_ ?_
  · rw [← pow_add]
    congr 1
    omega
  · rw [ha, hb, mul_smul, mul_smul, hα, hαT]
    exact hρ
  · rw [ha, hb, mul_smul, mul_smul, hβ, hβT]
    exact hσ

end DimTor.Lie.pTor
