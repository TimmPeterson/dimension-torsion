import DimTor.Lie.nTor.IntegralWitness
import Mathlib.Data.ZMod.Basic

/-! # Imposing the model relations, nilpotence, and a finite exponent -/

namespace DimTor.Lie.nTor.IntegralModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

/-- The multiples of an integer form a Lie ideal. -/
def multiples (L : Type*) [LieRing L] (N : ℤ) : LieIdeal ℤ L where
  toSubmodule := LinearMap.range (N • (LinearMap.id : L →ₗ[ℤ] L))
  lie_mem {x y} hy := by
    obtain ⟨z, rfl⟩ := hy
    refine ⟨⁅x, z⁆, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, lie_smul]

theorem smul_mem_multiples {L : Type*} [LieRing L] (N : ℤ) (x : L) :
    N • x ∈ multiples L N := ⟨x, rfl⟩

def relations {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) : LieIdeal ℤ (Free k) :=
  (evaluate c).ker ⊔ LieModule.lowerCentralSeries ℤ (Free k) (Free k) (k + 1 + M - 1) ⊔
    multiples (Free k) ((k + 1 : ℤ) ^ (M + 1))

abbrev Ring {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) := Free k ⧸ relations c M

def quotientMap {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) : Free k →ₗ⁅ℤ⁆ Ring c M :=
  { (relations c M).toSubmodule.mkQ with map_lie' := by intros; rfl }

theorem quotientMap_eq_zero {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) (x : Free k) :
    quotientMap c M x = 0 ↔ x ∈ relations c M := LieSubmodule.Quotient.mk_eq_zero'

theorem quotientMap_surjective {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) :
    Function.Surjective (quotientMap c M) := Submodule.mkQ_surjective _

theorem chain_relation {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) (hc : ∀ a, 0 < c a) (a : Inputs k) :
    quotientMap c M (shifted c a) = (k + 1 : ℤ) ^ c a • quotientMap c M (tupleLift a) := by
  have hz : shifted c a - (k + 1 : ℤ) ^ c a • tupleLift a ∈ (evaluate c).ker := by
    change evaluate c (shifted c a - (k + 1 : ℤ) ^ c a • tupleLift a) = 0
    rw [map_sub, map_smul, evaluate_shifted c hc, sub_self]
  have hm := (quotientMap_eq_zero c M _).mpr
    ((show (evaluate c).ker ≤ relations c M from le_sup_left.trans le_sup_left) hz)
  simpa only [map_sub, map_smul, sub_eq_zero] using hm

theorem lowerCentralSeries_eq_bot {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) :
    LieModule.lowerCentralSeries ℤ (Ring c M) (Ring c M) (k + 1 + M - 1) = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq (k + 1 + M - 1) (quotientMap_surjective c M)]
  apply le_antisymm _ bot_le
  rw [LieIdeal.map_le]
  rintro _ ⟨x, hx, rfl⟩
  change quotientMap c M x = 0
  exact (quotientMap_eq_zero c M x).mpr
    ((show LieModule.lowerCentralSeries ℤ (Free k) (Free k) (k + 1 + M - 1) ≤
      relations c M from le_sup_right.trans le_sup_left) hx)

def residue {k : ℕ} (c : Inputs k → ℕ) (M : ℕ) :
    Free k →ₗ[ℤ] ZMod ((k + 1) ^ (M + 1)) :=
  (Int.castAddHom (ZMod ((k + 1) ^ (M + 1)))).toIntLinearMap.comp (character c)

theorem residue_relations {k : ℕ}
    (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hc : ∀ a j, 0 < c a j)
    (hsep : ∀ ν : TupleRelation.Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0) :
    (relations (fun a => c a.1 a.2) M).toSubmodule ≤
      LinearMap.ker (residue (fun a => c a.1 a.2) M) := by
  change ((evaluate (fun a => c a.1 a.2)).ker.toSubmodule ⊔
    (LieModule.lowerCentralSeries ℤ (Free k) (Free k) (k + 1 + M - 1)).toSubmodule ⊔
      (multiples (Free k) ((k + 1 : ℤ) ^ (M + 1))).toSubmodule) ≤ _
  apply sup_le
  · apply sup_le
    · intro x hx
      change evaluate (fun a => c a.1 a.2) x = 0 at hx
      change ((coefficient k (evaluate (fun a => c a.1 a.2) x) : ℤ) :
        ZMod ((k + 1) ^ (M + 1))) = 0
      rw [hx, map_zero, Int.cast_zero]
    · intro x hx
      change ((character (fun a => c a.1 a.2) x : ℤ) : ZMod ((k + 1) ^ (M + 1))) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        lowerCentralSeries_dvd c M hc hsep hx
  · rintro x ⟨y, rfl⟩
    change ((character (fun a => c a.1 a.2) ((k + 1 : ℤ) ^ (M + 1) • y) : ℤ) :
      ZMod ((k + 1) ^ (M + 1))) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [map_smul]
    exact ⟨character (fun a => c a.1 a.2) y, by
      simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, smul_eq_mul]⟩

def quotientCharacter {k : ℕ}
    (c : TupleRelation.Index k → Fin (k + 1) → ℕ) (M : ℕ)
    (hc : ∀ a j, 0 < c a j)
    (hsep : ∀ ν : TupleRelation.Index k → Fin (k + 1) → ℕ,
      (∑ a, ∑ j, ν a j) ≤ k + 1 →
      (∑ a, ∑ j, ν a j * c a j) = M →
      ∃ a₀, ∀ a j, ν a j = if a = a₀ then 1 else 0) :
    Ring (fun a => c a.1 a.2) M →ₗ[ℤ] ZMod ((k + 1) ^ (M + 1)) :=
  (relations (fun a => c a.1 a.2) M).toSubmodule.liftQ
    (residue (fun a => c a.1 a.2) M) (residue_relations c M hc hsep)

end

end DimTor.Lie.nTor.IntegralModel
