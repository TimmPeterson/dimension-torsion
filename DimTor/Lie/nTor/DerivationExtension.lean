import Mathlib.Algebra.Lie.SemiDirect

/-! # Adjoining one generator that acts by a derivation -/

namespace DimTor.Lie.nTor.DerivationExtension

set_option backward.isDefEq.respectTransparency false

universe u v

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]

/-- The one-dimensional action, with the sign chosen for brackets on the right. -/
def action (D : LieDerivation R L L) : R →ₗ⁅R⁆ LieDerivation R L L where
  toLinearMap := LinearMap.toSpanSingleton R _ (-D)
  map_lie' {r s} := by
    change (r * s - s * r) • (-D) = ⁅r • (-D), s • (-D)⁆
    rw [mul_comm r s, sub_self, zero_smul, smul_lie, lie_smul, lie_self,
      smul_zero, smul_zero]

@[simp]
theorem action_apply (D : LieDerivation R L L) (r : R) : action D r = r • (-D) := rfl

abbrev Extension (D : LieDerivation R L L) := LieAlgebra.SemiDirectSum L R (action D)

/-- The adjoined generator `q`, satisfying `[x,q] = D x`. -/
def q (D : LieDerivation R L L) : Extension D :=
  LieAlgebra.SemiDirectSum.inr (action D) 1

@[simp]
theorem lie_inl_q (D : LieDerivation R L L) (x : L) :
    ⁅LieAlgebra.SemiDirectSum.inl (action D) x, q D⁆ =
      LieAlgebra.SemiDirectSum.inl (action D) (D x) := by
  change (⟨⁅x, 0⁆ + action D 0 0 - action D 1 x, ⁅(0 : R), 1⁆⟩ : Extension D) =
    ⟨D x, 0⟩
  simp only [action_apply, zero_smul, one_smul, LieDerivation.zero_apply,
    LieDerivation.neg_apply, lie_zero, zero_lie, zero_add, zero_sub, neg_neg]

/-- Iterating the bracket with `q` iterates the original derivation. -/
theorem right_ad_pow (D : LieDerivation R L L) (k : ℕ) (x : L) :
    ((-LieAlgebra.ad R (Extension D) (q D)) ^ k)
        (LieAlgebra.SemiDirectSum.inl (action D) x) =
      LieAlgebra.SemiDirectSum.inl (action D) ((D.toLinearMap ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    change -⁅q D, LieAlgebra.SemiDirectSum.inl (action D) ((D.toLinearMap ^ k) x)⁆ = _
    rw [← lie_skew, lie_inl_q, neg_neg]
    rfl

theorem smul_pow_apply (D : LieDerivation R L L) (a : R) (r : ℕ) (x : L) :
    (((a • D).toLinearMap) ^ r) x = a ^ r • (D.toLinearMap ^ r) x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' (a • D).toLinearMap r, Module.End.mul_apply, ih,
      pow_succ' D.toLinearMap r, Module.End.mul_apply]
    change (a • D) (a ^ r • (D.toLinearMap ^ r) x) = _
    simp only [LieDerivation.smul_apply, map_smul, smul_smul, pow_succ', mul_comm]
    rfl

end DimTor.Lie.nTor.DerivationExtension
