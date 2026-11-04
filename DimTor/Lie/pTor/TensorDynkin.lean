import DimTor.Lie.pTor.FilteredWords
import Mathlib.Algebra.Algebra.Opposite

/-!
# Dynkin projection on the tensor algebra of the additive module

The block operators `(r, z) ↦ (0, r • x + [z, x])` depend linearly on `x`.
Their tensor-algebra extension shows that Dynkin projection respects all
additive relations among the inputs, even when the Lie ring has torsion.
-/

namespace DimTor.Lie.pTor.Dynkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {R : Type u} {X : Type v} {L : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

/-- One step of a left-normed bracket, with a scalar coordinate for its first input. -/
def step (x : L) : Module.End R (R × L) where
  toFun v := (0, v.1 • x + ⁅v.2, x⁆)
  map_add' v v' := by
    ext <;> simp [add_smul, add_lie]
    abel
  map_smul' r v := by
    ext <;> simp [smul_add, smul_lie, smul_smul]

@[simp]
theorem step_apply (x : L) (r : R) (z : L) :
    step x (r, z) = (0, r • x + ⁅z, x⁆) := rfl

def stepLinear : L →ₗ[R] Module.End R (R × L) where
  toFun := step
  map_add' x y := by
    ext v <;> simp [step, smul_add, lie_add]
  map_smul' r x := by
    ext v <;> simp [step, lie_smul, smul_smul]

/-- Opposite multiplication composes the right actions in word order. -/
def tensorAction : TensorAlgebra R L →ₐ[R] (Module.End R (R × L))ᵐᵒᵖ :=
  TensorAlgebra.lift R ((MulOpposite.opLinearEquiv R).toLinearMap.comp stepLinear)

@[simp]
theorem tensorAction_ι (x : L) :
    tensorAction (TensorAlgebra.ι R x) = MulOpposite.op (step (R := R) x) := by
  rw [tensorAction, TensorAlgebra.lift_ι_apply]
  rfl

/-- Dynkin projection is a linear map on the tensor algebra of the additive module. -/
def tensorMap : TensorAlgebra R L →ₗ[R] L where
  toFun P := (MulOpposite.unop (tensorAction P) (1, 0)).2
  map_add' P Q := by simp
  map_smul' r P := by simp

theorem tensorAction_word_zero (f : X → L) (xs : List X) (z : L) :
    MulOpposite.unop (tensorAction ((xs.map (fun i => TensorAlgebra.ι R (f i))).prod))
      (0, z) = (0, wordAction (R := R) f xs z) := by
  induction xs generalizing z with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, _root_.map_mul, tensorAction_ι,
      MulOpposite.unop_mul, MulOpposite.unop_op, Module.End.mul_apply, step_apply,
      zero_smul, zero_add, ih, wordAction_cons]

theorem tensorMap_word (f : X → L) (xs : List X) :
    tensorMap ((xs.map (fun i => TensorAlgebra.ι R (f i))).prod) =
      word (R := R) f f xs := by
  cases xs with
  | nil => simp [tensorMap, word]
  | cons i xs =>
    simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.prod_cons,
      _root_.map_mul, tensorAction_ι, MulOpposite.unop_mul, MulOpposite.unop_op,
      Module.End.mul_apply, step_apply, one_smul, zero_lie, add_zero,
      tensorAction_word_zero, word]

/-- The free associative Dynkin map factors through the additive tensor algebra. -/
theorem tensorMap_associativeEval (f : X → L) (P : MonoidAlgebra R (FreeMonoid X)) :
    tensorMap (associativeEval (fun i => TensorAlgebra.ι R (f i)) P) = map f f P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [_root_.map_add, ih, ih']
  | single xs r => simp only [associativeEval_single, _root_.map_smul, tensorMap_word, map_single]

end

end DimTor.Lie.pTor.Dynkin
