import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.End

/-! # Triangular automorphisms of free groups -/

namespace DimTor.Grp.pTor.FreeGroupShear

variable {X Y : Type*}

/-- Fix the old generators and multiply each new generator by an old word. -/
def hom (w : Y → FreeGroup X) : FreeGroup (X ⊕ Y) →* FreeGroup (X ⊕ Y) :=
  FreeGroup.lift (Sum.elim (FreeGroup.of ∘ Sum.inl)
    (fun y => FreeGroup.of (Sum.inr y) * FreeGroup.map Sum.inl (w y)))

@[simp]
theorem hom_of_inl (w : Y → FreeGroup X) (x : X) :
    hom w (FreeGroup.of (Sum.inl x)) = FreeGroup.of (Sum.inl x) :=
  FreeGroup.lift_apply_of

@[simp]
theorem hom_of_inr (w : Y → FreeGroup X) (y : Y) :
    hom w (FreeGroup.of (Sum.inr y)) =
      FreeGroup.of (Sum.inr y) * FreeGroup.map Sum.inl (w y) :=
  FreeGroup.lift_apply_of

@[simp]
theorem hom_map_inl (w : Y → FreeGroup X) (x : FreeGroup X) :
    hom w (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl x := by
  have he : (hom w).comp (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
    ext i
    simp
  exact DFunLike.congr_fun he x

private theorem hom_comp_inverse (w : Y → FreeGroup X) :
    (hom w).comp (hom (fun y => (w y)⁻¹)) = MonoidHom.id _ := by
  ext i
  cases i <;> simp [mul_assoc]

/-- The inverse uses the inverse of each old word; no finiteness condition is needed. -/
def equiv (w : Y → FreeGroup X) : MulAut (FreeGroup (X ⊕ Y)) where
  toFun := hom w
  invFun := hom (fun y => (w y)⁻¹)
  left_inv x := by
    have h := hom_comp_inverse (fun y => (w y)⁻¹)
    simpa only [inv_inv, MonoidHom.comp_apply, MonoidHom.id_apply] using
      DFunLike.congr_fun h x
  right_inv x := DFunLike.congr_fun (hom_comp_inverse w) x
  map_mul' := (hom w).map_mul

@[simp]
theorem equiv_of_inl (w : Y → FreeGroup X) (x : X) :
    equiv w (FreeGroup.of (Sum.inl x)) = FreeGroup.of (Sum.inl x) := hom_of_inl w x

@[simp]
theorem equiv_of_inr (w : Y → FreeGroup X) (y : Y) :
    equiv w (FreeGroup.of (Sum.inr y)) =
      FreeGroup.of (Sum.inr y) * FreeGroup.map Sum.inl (w y) := hom_of_inr w y

@[simp]
theorem equiv_map_inl (w : Y → FreeGroup X) (x : FreeGroup X) :
    equiv w (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl x := hom_map_inl w x

/-- Extend an automorphism to a larger free group by fixing all new generators. -/
def extendHom (e : MulAut (FreeGroup X)) : FreeGroup (X ⊕ Y) →* FreeGroup (X ⊕ Y) :=
  FreeGroup.lift (Sum.elim (fun x => FreeGroup.map Sum.inl (e (FreeGroup.of x)))
    (FreeGroup.of ∘ Sum.inr))

@[simp]
theorem extendHom_of_inl (e : MulAut (FreeGroup X)) (x : X) :
    extendHom (Y := Y) e (FreeGroup.of (Sum.inl x)) =
      FreeGroup.map Sum.inl (e (FreeGroup.of x)) := FreeGroup.lift_apply_of

@[simp]
theorem extendHom_of_inr (e : MulAut (FreeGroup X)) (y : Y) :
    extendHom e (FreeGroup.of (Sum.inr y)) = FreeGroup.of (Sum.inr y) :=
  FreeGroup.lift_apply_of

@[simp]
theorem extendHom_map_inl (e : MulAut (FreeGroup X)) (x : FreeGroup X) :
    extendHom (Y := Y) e (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl (e x) := by
  have he : (extendHom (Y := Y) e).comp (FreeGroup.map Sum.inl) =
      (FreeGroup.map Sum.inl).comp e.toMonoidHom := by
    ext i
    simp
  exact DFunLike.congr_fun he x

private theorem extendHom_comp_inverse (e : MulAut (FreeGroup X)) :
    (extendHom (Y := Y) e).comp (extendHom e.symm) = MonoidHom.id _ := by
  ext i
  cases i <;> simp

def extend (e : MulAut (FreeGroup X)) : MulAut (FreeGroup (X ⊕ Y)) where
  toFun := extendHom e
  invFun := extendHom e.symm
  left_inv x := DFunLike.congr_fun (extendHom_comp_inverse e.symm) x
  right_inv x := DFunLike.congr_fun (extendHom_comp_inverse e) x
  map_mul' := (extendHom e).map_mul

@[simp]
theorem extend_of_inl (e : MulAut (FreeGroup X)) (x : X) :
    extend (Y := Y) e (FreeGroup.of (Sum.inl x)) =
      FreeGroup.map Sum.inl (e (FreeGroup.of x)) := extendHom_of_inl e x

@[simp]
theorem extend_of_inr (e : MulAut (FreeGroup X)) (y : Y) :
    extend e (FreeGroup.of (Sum.inr y)) = FreeGroup.of (Sum.inr y) := extendHom_of_inr e y

@[simp]
theorem extend_map_inl (e : MulAut (FreeGroup X)) (x : FreeGroup X) :
    extend (Y := Y) e (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl (e x) :=
  extendHom_map_inl e x

end DimTor.Grp.pTor.FreeGroupShear
