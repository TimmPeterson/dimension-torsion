import DimTor.Lie.pTor.WedgeLift
import DimTor.Lie.pTor.HeadTailAction
import Mathlib.Data.Fintype.Option

/-! # Input multisets and naturality of the integral wedge lift -/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v w

variable {R : Type u} [CommRing R] {X : Type v} {Y : Type w}

theorem associativeEval_generators_eq_mapDomain (σ : X → Y)
    (P : MonoidAlgebra R (FreeMonoid X)) :
    associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R)) P =
      Finsupp.mapDomain (FreeMonoid.map σ) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, Finsupp.mapDomain_add, ih, ih']
  | single xs r => rw [associativeEval_generators_single, Finsupp.mapDomain_single]

theorem associativeEval_generators_support (σ : X → Y) (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset X) = d)
    (ys : FreeMonoid Y)
    (hy : ys ∈ (associativeEval
      (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : R)) P).support) :
    (ys.toList : Multiset Y) = d.map σ := by
  classical
  rw [associativeEval_generators_eq_mapDomain] at hy
  obtain ⟨xs, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  simp only [FreeMonoid.toList_map, ← Multiset.map_coe, hP xs hx]

namespace WedgeLift

variable [DecidableEq X]

theorem lift_support {p : ℕ} (hp : p.Prime) (x y : X) (f : Fin (p - 2) → X)
    (xs : FreeMonoid X)
    (hx : xs ∈ (WordCharacters.expansion (lift hp x y f)).support) :
    (xs.toList : Multiset X) = Finset.univ.val.map (inputs x y f) := by
  classical
  change xs ∈ (FreeLieAlgebra.lift ℤ
    (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) (lift hp x y f)).support at hx
  rw [lift_associative] at hx
  apply associativeEval_generators_support (inputs x y f) Finset.univ.val _ _ xs hx
  intro ys hy
  rcases Finset.mem_union.mp (Finsupp.support_sub hy) with h | h
  · exact primeTensor_support p none ys h
  · exact primeTensor_support p (some none) ys h

omit [DecidableEq X] in
theorem inputs_comp {n : ℕ} (σ : X → Y) (x y : X) (f : Fin n → X) :
    σ ∘ inputs x y f = inputs (σ x) (σ y) (σ ∘ f) := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

theorem lift_expansion_natural [DecidableEq Y] {p : ℕ} (hp : p.Prime)
    (σ : X → Y) (x y : X) (f : Fin (p - 2) → X) :
    associativeEval (fun i => WordCharacters.generator (R := ℤ) (σ i))
      (WordCharacters.expansion (lift hp x y f)) =
        WordCharacters.expansion (lift hp (σ x) (σ y) (σ ∘ f)) := by
  change associativeEval (fun i : X => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : ℤ))
    (FreeLieAlgebra.lift ℤ (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
      (lift hp x y f)) =
    FreeLieAlgebra.lift ℤ (fun i : Y => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
      (lift hp (σ x) (σ y) (σ ∘ f))
  rw [lift_associative, lift_associative, associativeEval_substitute_generators]
  congr 1
  apply congrArg (associativeEval (R := ℤ))
  exact congrArg (fun h => fun i => WordCharacters.generator (R := ℤ) (h i))
    (inputs_comp σ x y f)

theorem lift_collapsedRow [DecidableEq Y] {p : ℕ} (hp : p.Prime)
    (σ : X → Y) (x y : X) (f : Fin (p - 2) → X) :
    HeadTail.collapsedRow σ (WordCharacters.expansion (lift hp x y f)) =
      ((p - 2).factorial : ℤ) • Seed.bracketRow (σ x) (σ y)
        (∏ i : Fin (p - 2), MvPolynomial.X (σ (f i))) := by
  change HeadTail.row (associativeEval _ _) = _
  rw [lift_expansion_natural]
  funext i
  exact lift_projection hp (σ x) (σ y) (σ ∘ f) i

omit [DecidableEq X] in
theorem inputs_multiset {n : ℕ} (x y : X) (f : Fin n → X) :
    Finset.univ.val.map (inputs x y f) = {x} + {y} + Finset.univ.val.map f := by
  change (Multiset.map (inputs x y f)
    (none ::ₘ ((none ::ₘ (Finset.univ : Finset (Fin n)).val.map some).map some))) = _
  simp only [Multiset.map_cons, Multiset.map_map, inputs]
  rfl

end WedgeLift

end

end DimTor.Lie.pTor
