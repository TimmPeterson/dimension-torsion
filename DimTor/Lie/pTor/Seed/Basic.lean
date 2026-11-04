import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Module

/-!
# Wedge terms and coefficient probes for the finite construction

Rows represent a distinguished first input followed by a symmetric context.
The bracket row is the elementary Koszul boundary `i ⊗ jP - j ⊗ iP`.
-/

namespace DimTor.Lie.pTor.Seed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v

variable {X : Type u} {R : Type v} [CommRing R] [DecidableEq X]

def bracketRow (i j : X) (P : MvPolynomial X R) : X → MvPolynomial X R :=
  Pi.single i (MvPolynomial.X j * P) - Pi.single j (MvPolynomial.X i * P)

@[simp]
theorem bracketRow_apply (i j k : X) (P : MvPolynomial X R) :
    bracketRow i j P k =
      (if k = i then MvPolynomial.X j * P else 0) -
        (if k = j then MvPolynomial.X i * P else 0) := by
  simp [bracketRow, Pi.single_apply, eq_comm]

/-- Extract one symmetric-context coefficient from one outer component. -/
def rowCoeff (i : X) (d : X →₀ ℕ) : (X → MvPolynomial X R) →ₗ[R] R :=
  (MvPolynomial.lcoeff R d).comp (LinearMap.proj i)

omit [DecidableEq X] in
@[simp]
theorem rowCoeff_apply (i : X) (d : X →₀ ℕ) (C : X → MvPolynomial X R) :
    rowCoeff i d C = (C i).coeff d := rfl

/-- A single wedge term paired with a linear detecting functional. -/
structure WedgePair (X : Type u) where
  left : X
  right : X
  context : X →₀ ℕ
  coefficient : ℤ
  probe : (X → MvPolynomial X ℤ) →ₗ[ℤ] ℤ

namespace WedgePair

def row (C : WedgePair X) : X → MvPolynomial X ℤ :=
  C.coefficient • bracketRow C.left C.right (MvPolynomial.monomial C.context 1)

/-- The contraction of the first tensor component of this rank-one term. -/
def contract [Fintype X] (C : WedgePair X) (u : X) (P : MvPolynomial X ℤ) :
    MvPolynomial X ℤ :=
  ∑ i : X, C.probe (bracketRow i u P) • C.row i

def trace (C : WedgePair X) : ℤ := C.probe C.row

theorem coeff_contract [Fintype X] (C : WedgePair X) (u : X)
    (P : MvPolynomial X ℤ) (d : X →₀ ℕ) :
    (C.contract u P).coeff d =
      ∑ i : X, (C.row i).coeff d * C.probe (bracketRow i u P) := by
  simp only [contract, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  simp only [smul_eq_mul, mul_comm]

/-- Change the sign of the wedge term while retaining its detecting functional. -/
def negTerm (C : WedgePair X) : WedgePair X :=
  { C with coefficient := -C.coefficient }

@[simp]
theorem negTerm_row (C : WedgePair X) : C.negTerm.row = -C.row := by
  simp only [row, negTerm, neg_smul]

@[simp]
theorem negTerm_trace (C : WedgePair X) : C.negTerm.trace = -C.trace := by
  change C.probe C.negTerm.row = -C.probe C.row
  rw [negTerm_row, map_neg]

@[simp]
theorem negTerm_contract [Fintype X] (C : WedgePair X) (u : X) (P : MvPolynomial X ℤ) :
    C.negTerm.contract u P = -C.contract u P := by
  change (∑ i : X, C.probe (bracketRow i u P) • C.negTerm.row i) = _
  simp only [negTerm_row, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, contract]

theorem contract_eq [Fintype X] (C : WedgePair X) (u : X) (P : MvPolynomial X ℤ) :
    C.contract u P = C.coefficient •
      (C.probe (bracketRow C.left u P) •
        (MvPolynomial.X C.right * MvPolynomial.monomial C.context 1) -
       C.probe (bracketRow C.right u P) •
        (MvPolynomial.X C.left * MvPolynomial.monomial C.context 1)) := by
  simp only [contract, row, Pi.smul_apply, bracketRow_apply]
  simp only [smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  module

end WedgePair

end

end DimTor.Lie.pTor.Seed
