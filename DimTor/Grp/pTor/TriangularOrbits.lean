import DimTor.Grp.pTor.TriangularAction
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! # Erasing the extra letters along a triangular orbit -/

namespace DimTor.Grp.pTor

set_option backward.isDefEq.respectTransparency false

variable {G H : Type*} [Group G] [Group H]

theorem automorphism_zpow_natural (f : G →* H) (e : MulAut G) (d : MulAut H)
    (h : ∀ x, f (e x) = d (f x)) (k : ℤ) (x : G) : f ((e ^ k) x) = (d ^ k) (f x) := by
  have hi (y : G) : f (e⁻¹ y) = d⁻¹ (f y) := by
    apply d.injective
    rw [MulAut.apply_inv_self, ← h, MulAut.apply_inv_self]
  have hp (a : MulAut G) (b : MulAut H) (hab : ∀ y, f (a y) = b (f y)) (n : ℕ) :
      f ((a ^ n) x) = (b ^ n) (f x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hab, ih]
  cases k with
  | ofNat n => exact hp e d h n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]; exact hp e⁻¹ d⁻¹ hi (n + 1)

theorem automorphism_zpow_mem (e : MulAut G) (K : Subgroup G)
    (he : ∀ x ∈ K, e x ∈ K) (hi : ∀ x ∈ K, e⁻¹ x ∈ K)
    {x : G} (hx : x ∈ K) (k : ℤ) : (e ^ k) x ∈ K := by
  have hp (a : MulAut G) (ha : ∀ y ∈ K, a y ∈ K) (n : ℕ) : (a ^ n) x ∈ K := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact ha _ ih
  cases k with
  | ofNat n => exact hp e he n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hp e⁻¹ hi (n + 1)

theorem automorphism_zpow_mem_closure (e : MulAut G) (S : Set G)
    (he : ∀ x ∈ S, e x ∈ Subgroup.closure S)
    (hi : ∀ x ∈ S, e⁻¹ x ∈ Subgroup.closure S)
    {x : G} (hx : x ∈ S) (k : ℤ) : (e ^ k) x ∈ Subgroup.closure S := by
  have hclosure (a : MulAut G) (ha : ∀ y ∈ S, a y ∈ Subgroup.closure S) :
      ∀ y ∈ Subgroup.closure S, a y ∈ Subgroup.closure S := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact ha y hy
    | one => simpa only [map_one] using (Subgroup.closure S).one_mem
    | mul y z _ _ hy hz => simpa only [map_mul] using (Subgroup.closure S).mul_mem hy hz
    | inv y _ hy => simpa only [map_inv] using (Subgroup.closure S).inv_mem hy
  exact automorphism_zpow_mem e _ (hclosure e he) (hclosure e⁻¹ hi)
    (Subgroup.subset_closure hx) k

theorem triangular_pair_orbit (e : MulAut G) (f : G →* H) (K : Subgroup H)
    {x r : G} (hx : e x = x * r) (hr : e r = r)
    (hfx : f x ∈ K) (hfr : f r ∈ K) (k : ℤ) : f ((e ^ k) x) ∈ K := by
  let S : Set G := {x, r}
  let C := Subgroup.closure S
  have hxc : x ∈ C := Subgroup.subset_closure (by simp [S])
  have hrc : r ∈ C := Subgroup.subset_closure (by simp [S])
  have hir : e⁻¹ r = r := by
    apply e.injective
    simpa only [MulAut.apply_inv_self] using hr.symm
  have hix : e⁻¹ x = x * r⁻¹ := by
    apply e.injective
    simp only [MulAut.apply_inv_self, map_mul, map_inv, hx, hr, mul_inv_cancel_right]
  have hm : (e ^ k) x ∈ C := automorphism_zpow_mem_closure e S
    (by rintro y (rfl | rfl); rw [hx]; exact C.mul_mem hxc hrc; rw [hr]; exact hrc)
    (by rintro y (rfl | rfl); rw [hix]; exact C.mul_mem hxc (C.inv_mem hrc); rw [hir]; exact hrc)
    (by simp [S]) k
  have hc : C ≤ K.comap f := (K.comap f).closure_le.mpr (by
    rintro y (rfl | rfl); exact hfx; exact hfr)
  exact hc hm

theorem triangular_chain_orbit (e : MulAut G) (f : G →* H) (K : Subgroup H)
    {x y r : G} (hx : e x = x * y) (hy : e y = y * r) (hr : e r = r)
    (hfx : f x ∈ K) (hfy : f y ∈ K) (hfr : f r ∈ K) (k : ℤ) : f ((e ^ k) x) ∈ K := by
  let S : Set G := {x, y, r}
  let C := Subgroup.closure S
  have hxc : x ∈ C := Subgroup.subset_closure (by simp [S])
  have hyc : y ∈ C := Subgroup.subset_closure (by simp [S])
  have hrc : r ∈ C := Subgroup.subset_closure (by simp [S])
  have hir : e⁻¹ r = r := by
    apply e.injective
    simpa only [MulAut.apply_inv_self] using hr.symm
  have hiy : e⁻¹ y = y * r⁻¹ := by
    apply e.injective
    simp only [MulAut.apply_inv_self, map_mul, map_inv, hy, hr, mul_inv_cancel_right]
  have hix : e⁻¹ x = x * r * y⁻¹ := by
    apply e.injective
    simp only [MulAut.apply_inv_self, map_mul, map_inv, hx, hy, hr]
    rw [mul_assoc x y r, mul_inv_cancel_right]
  have hm : (e ^ k) x ∈ C := automorphism_zpow_mem_closure e S
    (by
      rintro a (rfl | rfl | rfl)
      · rw [hx]; exact C.mul_mem hxc hyc
      · rw [hy]; exact C.mul_mem hyc hrc
      · rw [hr]; exact hrc)
    (by
      rintro a (rfl | rfl | rfl)
      · rw [hix]; exact C.mul_mem (C.mul_mem hxc hrc) (C.inv_mem hyc)
      · rw [hiy]; exact C.mul_mem hyc (C.inv_mem hrc)
      · rw [hir]; exact hrc)
    (by simp [S]) k
  have hc : C ≤ K.comap f := (K.comap f).closure_le.mpr (by
    rintro a (rfl | rfl | rfl); exact hfx; exact hfy; exact hfr)
  exact hc hm

namespace TriangularAction

variable {X Y Z : Type*}

def erase : FreeGroup (Letter X Y Z) →* FreeGroup X :=
  FreeGroup.lift (fun i => match i with
    | .inl (.inl (.inl x)) => FreeGroup.of x
    | _ => 1)

@[simp]
theorem erase_oldMap (g : FreeGroup X) : erase (Y := Y) (Z := Z) (oldMap g) = g := by
  have h : (erase (X := X) (Y := Y) (Z := Z)).comp oldMap = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    simp [oldMap, erase, oldLetter]
  exact DFunLike.congr_fun h g

@[simp]
theorem erase_old (x : X) : erase (Y := Y) (Z := Z) (FreeGroup.of (oldLetter x)) = FreeGroup.of x := by
  simp [erase, oldLetter]

@[simp]
theorem erase_marked (y : Y) : erase (X := X) (Z := Z) (FreeGroup.of (markedLetter y)) = 1 := by
  simp [erase, markedLetter]

@[simp]
theorem erase_terminal (z : Z) : erase (X := X) (Y := Y) (FreeGroup.of (terminalLetter z)) = 1 := by
  simp [erase, terminalLetter]

@[simp]
theorem erase_initial (z : Z) : erase (X := X) (Y := Y) (FreeGroup.of (initialLetter z)) = 1 := by
  simp [erase, initialLetter]

theorem erase_orbit_marked (w : Y → FreeGroup X) (r : Z → FreeGroup X) (y : Y) (k : ℤ) :
    erase ((automorphism w r ^ k) (FreeGroup.of (markedLetter y))) ∈ Subgroup.zpowers (w y) := by
  apply triangular_pair_orbit _ erase _ (automorphism_marked w r y) (automorphism_oldMap w r (w y))
  · simp only [erase_marked]; exact Subgroup.one_mem _
  · rw [erase_oldMap]; exact Subgroup.mem_zpowers _

theorem erase_orbit_terminal (w : Y → FreeGroup X) (r : Z → FreeGroup X) (z : Z) (k : ℤ) :
    erase ((automorphism w r ^ k) (FreeGroup.of (terminalLetter z))) ∈ Subgroup.zpowers (r z) := by
  apply triangular_pair_orbit _ erase _ (automorphism_terminal w r z) (automorphism_oldMap w r (r z))
  · simp only [erase_terminal]; exact Subgroup.one_mem _
  · rw [erase_oldMap]; exact Subgroup.mem_zpowers _

theorem erase_orbit_initial (w : Y → FreeGroup X) (r : Z → FreeGroup X) (z : Z) (k : ℤ) :
    erase ((automorphism w r ^ k) (FreeGroup.of (initialLetter z))) ∈ Subgroup.zpowers (r z) := by
  apply triangular_chain_orbit _ erase _ (automorphism_initial w r z) (automorphism_terminal w r z)
    (automorphism_oldMap w r (r z))
  · simp only [erase_initial]; exact Subgroup.one_mem _
  · simp only [erase_terminal]; exact Subgroup.one_mem _
  · rw [erase_oldMap]; exact Subgroup.mem_zpowers _

end TriangularAction

end DimTor.Grp.pTor
