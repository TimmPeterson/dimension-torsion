import DimTor.Lie.pTor.HeadTail
import DimTor.Lie.pTor.Seed.Basic
import DimTor.Lie.pTor.WordCharacters
import DimTor.Lie.pTor.Substitution

/-! # Symmetric-tail rows of successive brackets -/

namespace DimTor.Lie.pTor.HeadTail

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {R : Type u} [CommRing R] {X : Type v} [DecidableEq X]

open WordCharacters

def row : Algebra R X →ₗ[R] (X → MvPolynomial X R) := LinearMap.pi map

@[simp]
theorem row_single (xs : FreeMonoid X) (r : R) :
    row (MonoidAlgebra.single xs r) = r • (fun i => word (R := R) i xs.toList) := by
  funext i
  exact map_single i xs r

theorem map_wordAction (a : X) (xs : List X) (P : Algebra R X)
    (hP : Dynkin.constantCoeff P = 0) (hS : symmetrize P = 0) :
    map a (Dynkin.wordAction (R := R) (generator (R := R)) xs P) =
      map a P * (xs.map (MvPolynomial.X : X → MvPolynomial X R)).prod := by
  induction xs generalizing P with
  | nil => simp
  | cons i xs ih =>
    rw [Dynkin.wordAction_cons, ih _ (constantCoeff_lie _ _) (symmetrize_lie _ _)]
    have hi : Dynkin.constantCoeff (generator (R := R) i) = 0 := by
      exact Dynkin.constantCoeff_expand (R := R) (.of i)
    rw [map_lie a hP hi, hS, mul_zero, sub_zero]
    simp [generator, mul_assoc]

theorem row_wordAction_bracket (i j : X) (xs : List X) :
    row (Dynkin.wordAction (R := R) (generator (R := R)) xs
      ⁅generator (R := R) i, generator (R := R) j⁆) =
        Seed.bracketRow i j ((xs.map (MvPolynomial.X : X → MvPolynomial X R)).prod) := by
  funext a
  change map (R := R) a _ = _
  rw [map_wordAction a xs _ (constantCoeff_lie _ _) (symmetrize_lie _ _)]
  have hc (k : X) : Dynkin.constantCoeff (generator (R := R) k) = 0 := by
    exact Dynkin.constantCoeff_expand (R := R) (.of k)
  rw [map_lie a (hc i) (hc j)]
  simp [generator, word, Seed.bracketRow, Pi.single_apply, eq_comm, sub_mul]

variable {A : Type w}

def collapsedRow (σ : A → X) : Algebra R A →ₗ[R] (X → MvPolynomial X R) :=
  row.comp (associativeEval (fun a => generator (R := R) (σ a))).toLinearMap

@[simp]
theorem collapsedRow_single (σ : A → X) (xs : FreeMonoid A) (r : R) :
    collapsedRow σ (MonoidAlgebra.single xs r) =
      r • (fun i => word (R := R) i (xs.toList.map σ)) := by
  change row (associativeEval _ _) = _
  rw [show (fun a => generator (R := R) (σ a)) =
    (fun a => MonoidAlgebra.single (FreeMonoid.of (σ a)) (1 : R)) from rfl,
    associativeEval_generators_single, row_single, FreeMonoid.toList_map]

theorem linear_collapsedRow {M : Type*} [AddCommGroup M] [Module R M]
    (σ : A → X) (h : (X → MvPolynomial X R) →ₗ[R] M) (P : Algebra R A) :
    WordCharacters.linear (R := R) (fun xs => h (fun i => word (R := R) i (xs.map σ))) P =
      h (collapsedRow σ P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih']
  | single xs r => simp only [WordCharacters.linear_single, collapsedRow_single, map_smul]

theorem collapsedRow_wordAction_bracket (σ : A → X) (i j : A) (xs : List A) :
    collapsedRow σ (Dynkin.wordAction (R := R) (generator (R := R)) xs
      ⁅generator (R := R) i, generator (R := R) j⁆) =
        Seed.bracketRow (σ i) (σ j)
          ((xs.map (fun a => (MvPolynomial.X (σ a) : MvPolynomial X R))).prod) := by
  let h := associativeEval (R := R) (fun a => generator (R := R) (σ a))
  have he (ys : List A) (P : Algebra R A) :
      h (Dynkin.wordAction (R := R) (generator (R := R)) ys P) =
        Dynkin.wordAction (R := R) (generator (R := R)) (ys.map σ) (h P) := by
    induction ys generalizing P with
    | nil => rfl
    | cons a ys ih =>
      simp only [Dynkin.wordAction_cons, List.map_cons, ih]
      congr 1
      rw [← AlgHom.coe_toLieHom, LieHom.map_lie]
      congr 1
      simp [h, generator]
  change row (h _) = _
  rw [he]
  have hb : h ⁅generator (R := R) i, generator (R := R) j⁆ =
      ⁅generator (R := R) (σ i), generator (R := R) (σ j)⁆ := by
    rw [← AlgHom.coe_toLieHom, LieHom.map_lie]
    simp [h, generator]
  rw [hb, row_wordAction_bracket]
  simp only [List.map_map, Function.comp_def]

end

end DimTor.Lie.pTor.HeadTail
