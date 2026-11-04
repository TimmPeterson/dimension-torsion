import DimTor.Grp.pTor.TriangularAction
import DimTor.Grp.LowerCentral
import DimTor.Grp.pTor.MagnusModel
import Mathlib.GroupTheory.SemidirectProduct

/-! # The semidirect group realizing marked words and relation chains -/

namespace DimTor.Grp.pTor.Presentation

noncomputable section

open TriangularAction
open scoped commutatorElement

variable {X Y Z : Type*}

abbrev Base (X Y Z : Type*) (c : ℕ) :=
  MagnusModel.Group ℤ (Letter X Y Z) c

def action (c : ℕ) (w : Y → FreeGroup X) (r : Z → FreeGroup X) :
    Multiplicative ℤ →* MulAut (Base X Y Z c) where
  toFun a := MagnusModel.automorphism ℤ _ c (automorphism w r) ^ a.toAdd
  map_one' := zpow_zero _
  map_mul' a b := zpow_add _ a.toAdd b.toAdd

abbrev Group (c : ℕ) (w : Y → FreeGroup X) (r : Z → FreeGroup X) :=
  Base X Y Z c ⋊[action c w r] Multiplicative ℤ

variable (c : ℕ) (w : Y → FreeGroup X) (r : Z → FreeGroup X)

def baseMap : FreeGroup (Letter X Y Z) →* Group c w r :=
  SemidirectProduct.inl.comp (MagnusModel.quotientMap ℤ _ c)

def generator (i : Letter X Y Z) : Group c w r := baseMap c w r (FreeGroup.of i)

def oldWord : FreeGroup X →* Group c w r := (baseMap c w r).comp oldMap

/-- This orientation makes `q⁻¹ x q` equal to the triangular automorphism. -/
def q : Group c w r := SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ))

theorem conjugate_baseMap (g : FreeGroup (Letter X Y Z)) :
    (q c w r)⁻¹ * baseMap c w r g * q c w r =
      baseMap c w r (automorphism w r g) := by
  have h := SemidirectProduct.inl_aut (φ := action c w r)
    (Multiplicative.ofAdd (1 : ℤ)) (MagnusModel.quotientMap ℤ _ c g)
  simpa [q, baseMap, action] using h.symm

/-- The reference uses `a⁻¹ b⁻¹ a b`, which is Mathlib's `⁅a⁻¹,b⁻¹⁆`. -/
theorem commutator_baseMap (g : FreeGroup (Letter X Y Z)) :
    ⁅(baseMap c w r g)⁻¹, (q c w r)⁻¹⁆ =
      baseMap c w r (g⁻¹ * automorphism w r g) := by
  calc
    _ = (baseMap c w r g)⁻¹ * ((q c w r)⁻¹ * baseMap c w r g * q c w r) := by
      simp only [commutatorElement_def, inv_inv, mul_assoc]
    _ = _ := by rw [conjugate_baseMap, map_mul, map_inv]

@[simp]
theorem commutator_old (x : X) :
    ⁅(generator c w r (oldLetter x))⁻¹, (q c w r)⁻¹⁆ = 1 := by
  simp only [generator, commutator_baseMap, automorphism_old, inv_mul_cancel, map_one]

@[simp]
theorem commutator_marked (y : Y) :
    ⁅(generator c w r (markedLetter y))⁻¹, (q c w r)⁻¹⁆ = oldWord c w r (w y) := by
  simp only [generator, commutator_baseMap, automorphism_marked, inv_mul_cancel_left]
  rfl

@[simp]
theorem commutator_terminal (z : Z) :
    ⁅(generator c w r (terminalLetter z))⁻¹, (q c w r)⁻¹⁆ = oldWord c w r (r z) := by
  simp only [generator, commutator_baseMap, automorphism_terminal, inv_mul_cancel_left]
  rfl

@[simp]
theorem commutator_initial (z : Z) :
    ⁅(generator c w r (initialLetter z))⁻¹, (q c w r)⁻¹⁆ =
      generator c w r (terminalLetter z) := by
  simp only [generator, commutator_baseMap, automorphism_initial, inv_mul_cancel_left]

theorem marked_mem_lowerCentralSeries (y : Y) :
    oldWord c w r (w y) ∈ lowerCentralSeries (Group c w r) 1 := by
  rw [← commutator_marked]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem terminal_mem_lowerCentralSeries (z : Z) :
    generator c w r (terminalLetter z) ∈ lowerCentralSeries (Group c w r) 1 := by
  rw [← commutator_initial]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem relation_mem_lowerCentralSeries (z : Z) :
    oldWord c w r (r z) ∈ lowerCentralSeries (Group c w r) 2 := by
  rw [← commutator_terminal]
  exact Subgroup.commutator_mem_commutator
    ((lowerCentralSeries (Group c w r) 1).inv_mem (terminal_mem_lowerCentralSeries c w r z))
    (Subgroup.mem_top _)

theorem zpow_apply_of_fixed {G : Type*} [_root_.Group G] (e : MulAut G)
    {x : G} (hx : e x = x) (k : ℤ) : (e ^ k) x = x := by
  have hp (a : MulAut G) (ha : a x = x) (m : ℕ) : (a ^ m) x = x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, MulAut.mul_apply, ha, ih]
  cases k with
  | ofNat m => exact hp e hx m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    apply hp
    simpa only [MulAut.inv_apply_self] using (congrArg (fun z => e⁻¹ z) hx).symm

/-- A top-degree old word is central both in the nilpotent base and under the action. -/
theorem oldWord_mem_center (hc : 0 < c) {g : FreeGroup X}
    (hg : g ∈ lowerCentralSeries (FreeGroup X) (c - 1)) :
    oldWord c w r g ∈ Subgroup.center (Group c w r) := by
  let v : Base X Y Z c := MagnusModel.quotientMap ℤ _ c (oldMap g)
  have hv : v ∈ lowerCentralSeries (Base X Y Z c) (c - 1) :=
    lowerCentralSeries.map ((MagnusModel.quotientMap ℤ _ c).comp oldMap) (c - 1)
      (Subgroup.mem_map_of_mem _ hg)
  have hcenter : v ∈ Subgroup.center (Base X Y Z c) := by
    rw [Subgroup.mem_center_iff]
    intro b
    have hcomm := Subgroup.commutator_mem_commutator hv (Subgroup.mem_top b)
    change ⁅v, b⁆ ∈ lowerCentralSeries (Base X Y Z c) (c - 1 + 1) at hcomm
    rw [Nat.sub_add_cancel hc, MagnusModel.lowerCentralSeries_eq_bot] at hcomm
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  have hfix : MagnusModel.automorphism ℤ _ c (automorphism w r) v = v := by
    simp only [v, MagnusModel.automorphism_quotientMap, automorphism_oldMap]
  have haction (a : Multiplicative ℤ) : action c w r a v = v :=
    zpow_apply_of_fixed _ hfix a.toAdd
  change SemidirectProduct.inl v ∈ Subgroup.center (Group c w r)
  rw [Subgroup.mem_center_iff]
  intro a
  apply SemidirectProduct.ext
  · simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, haction] using
        Subgroup.mem_center_iff.mp hcenter a.left
  · simp

end

end DimTor.Grp.pTor.Presentation
