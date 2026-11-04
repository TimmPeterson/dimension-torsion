import DimTor.Lie.pTor.WordCharacters
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Tactic.NoncommRing

/-! # Derivations obtained by replacing letters in associative words -/

namespace DimTor.Lie.nTor.WordDerivation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor.WordCharacters

universe u v

variable {R : Type u} [CommRing R] {X : Type v}

/-- Replace one letter at a time, and sum over its positions. -/
def word (d : X → Algebra R X) : List X → Algebra R X
  | [] => 0
  | i :: xs => d i * MonoidAlgebra.single (FreeMonoid.ofList xs) 1 +
      generator i * word d xs

/-- The linear extension of replacement on words. -/
def map (d : X → Algebra R X) : Algebra R X →ₗ[R] Algebra R X :=
  Finsupp.linearCombination R (fun xs => word d xs.toList)

@[simp]
theorem map_single (d : X → Algebra R X) (xs : FreeMonoid X) (r : R) :
    map d (MonoidAlgebra.single xs r) = r • word d xs.toList :=
  Finsupp.linearCombination_single _ _ _

@[simp]
theorem map_generator (d : X → Algebra R X) (i : X) :
    map d (generator i) = d i := by
  simp [generator, word, ← MonoidAlgebra.one_def]

theorem word_append (d : X → Algebra R X) (xs ys : List X) :
    word d (xs ++ ys) =
      word d xs * MonoidAlgebra.single (FreeMonoid.ofList ys) 1 +
      MonoidAlgebra.single (FreeMonoid.ofList xs) 1 * word d ys := by
  induction xs with
  | nil => simp [word, ← MonoidAlgebra.one_def]
  | cons i xs ih =>
    simp only [List.cons_append, word, ih]
    have h (zs : List X) :
        MonoidAlgebra.single (FreeMonoid.ofList (i :: zs)) (1 : R) =
          generator i * MonoidAlgebra.single (FreeMonoid.ofList zs) 1 := by
      rw [generator, MonoidAlgebra.single_mul_single, one_mul]
      rfl
    have happ : MonoidAlgebra.single (FreeMonoid.ofList (xs ++ ys)) (1 : R) =
        MonoidAlgebra.single (FreeMonoid.ofList xs) 1 *
          MonoidAlgebra.single (FreeMonoid.ofList ys) 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
      rfl
    rw [h, happ]
    noncomm_ring

/-- The associative product rule, valid without commutativity of the word algebra. -/
theorem map_mul (d : X → Algebra R X) (P Q : Algebra R X) :
    map d (P * Q) = map d P * Q + P * map d Q := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' ih ih' => simp only [add_mul, _root_.map_add, ih, ih']; abel
  | single xs r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add Q Q' ih ih' => simp only [mul_add, _root_.map_add, ih, ih']; abel
    | single ys s =>
      rw [MonoidAlgebra.single_mul_single, map_single, FreeMonoid.toList_mul, word_append]
      simp only [map_single, FreeMonoid.ofList_toList]
      have hs (zs : FreeMonoid X) (a : R) :
          (Finsupp.single zs a : Algebra R X) = a • Finsupp.single zs (1 : R) := by
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs ys s, hs xs r]
      simp only [MonoidAlgebra.single]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm s r]

/-- Every replacement derivation is a derivation of the commutator Lie algebra. -/
def lie (d : X → Algebra R X) : LieDerivation R (Algebra R X) (Algebra R X) where
  toLinearMap := map d
  leibniz' P Q := by
    simp only [LieRing.of_associative_ring_bracket, _root_.map_sub, map_mul]
    noncomm_ring

end

end DimTor.Lie.nTor.WordDerivation
