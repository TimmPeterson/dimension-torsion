import DimTor.Lie.pTor.Seed.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# The explicit rank-three seed

The two summands of each `C_a` in Section 7 are separated into individual
rank-one terms. This leaves the operator and its trace unchanged and makes
every term a single wedge with a context of degree `n = p - 2`.
-/

namespace DimTor.Lie.pTor.Seed.RankThree

noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

/-- Exponents of the variables `x`, `y`, and `z`, in that order. -/
def degree (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] theorem degree_zero (a b c : ℕ) : degree a b c 0 = a := by simp [degree]
@[simp] theorem degree_one (a b c : ℕ) : degree a b c 1 = b := by simp [degree]
@[simp] theorem degree_two (a b c : ℕ) : degree a b c 2 = c := by simp [degree]

theorem eq_degree (d : Fin 3 →₀ ℕ) : d = degree (d 0) (d 1) (d 2) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem degree_sum (a b c : ℕ) : (degree a b c).sum (fun _ m => m) = a + b + c := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_three]

@[simp]
theorem degree_eq_iff (a b c a' b' c' : ℕ) :
    degree a b c = degree a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun d => d 0) h,
      by simpa using congrArg (fun d => d 1) h,
      by simpa using congrArg (fun d => d 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp]
theorem single_zero_add_degree (a b c : ℕ) :
    Finsupp.single (0 : Fin 3) 1 + degree a b c = degree (a + 1) b c := by
  ext i
  fin_cases i <;> simp [degree, Nat.add_comm]

@[simp]
theorem single_one_add_degree (a b c : ℕ) :
    Finsupp.single (1 : Fin 3) 1 + degree a b c = degree a (b + 1) c := by
  ext i
  fin_cases i <;> simp [degree, Nat.add_comm]

@[simp]
theorem single_two_add_degree (a b c : ℕ) :
    Finsupp.single (2 : Fin 3) 1 + degree a b c = degree a b (c + 1) := by
  ext i
  fin_cases i <;> simp [degree, Nat.add_comm]

theorem X_mul_monomial_one (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    MvPolynomial.X i * MvPolynomial.monomial d (1 : ℤ) =
      MvPolynomial.monomial (Finsupp.single i 1 + d) (1 : ℤ) := by
  exact (MvPolynomial.monomial_mul (s := Finsupp.single i 1) (s' := d)
    (a := (1 : ℤ)) (b := 1)).trans (by rw [mul_one])

def xy (n : ℕ) (a : Fin (n + 1)) : WedgePair (Fin 3) where
  left := 0
  right := 1
  context := degree a 0 (n - a)
  coefficient := (a : ℤ) + 1
  probe := rowCoeff 1 (degree (a + 1) 0 (n - a))

def zy (n : ℕ) (a : Fin (n + 1)) : WedgePair (Fin 3) where
  left := 2
  right := 1
  context := degree (n - a) 0 a
  coefficient := (a : ℤ) + 1
  probe := rowCoeff 1 (degree (n - a) 0 (a + 1))

def xz (n : ℕ) (a : Fin (n + 1)) : WedgePair (Fin 3) where
  left := 0
  right := 2
  context := degree a 0 (n - a)
  coefficient := 1
  probe := -rowCoeff 0 (degree a 0 (n - a + 1))

/-- The three families together give a finite list of rank-one wedge terms. -/
def pair (n : ℕ) (s : Fin 3 × Fin (n + 1)) : WedgePair (Fin 3) :=
  ![xy n s.2, zy n s.2, xz n s.2] s.1

theorem pair_context_degree (n : ℕ) (s : Fin 3 × Fin (n + 1)) :
    (pair n s).context.sum (fun _ m => m) = n := by
  rcases s with ⟨i, a⟩
  have ha := a.isLt
  fin_cases i <;> simp [pair, xy, zy, xz] <;> omega

theorem pair_left_ne_right (n : ℕ) (s : Fin 3 × Fin (n + 1)) :
    (pair n s).left ≠ (pair n s).right := by
  rcases s with ⟨i, a⟩
  fin_cases i <;> simp [pair, xy, zy, xz]

@[simp]
theorem xy_trace (n : ℕ) (a : Fin (n + 1)) : (xy n a).trace = -((a : ℤ) + 1) := by
  rw [WedgePair.trace, WedgePair.row, map_smul]
  simp [xy, rowCoeff_apply, bracketRow_apply,
    X_mul_monomial_one]

@[simp]
theorem zy_trace (n : ℕ) (a : Fin (n + 1)) : (zy n a).trace = -((a : ℤ) + 1) := by
  rw [WedgePair.trace, WedgePair.row, map_smul]
  simp [zy, rowCoeff_apply, bracketRow_apply,
    X_mul_monomial_one]

@[simp]
theorem xz_trace (n : ℕ) (a : Fin (n + 1)) : (xz n a).trace = -1 := by
  simp [xz, WedgePair.trace, WedgePair.row, rowCoeff_apply, bracketRow_apply,
    X_mul_monomial_one]

theorem sum_fin_twice_succ (m : ℕ) :
    (∑ a : Fin m, (2 : ℤ) * ((a : ℤ) + 1)) = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem sum_trace (n : ℕ) :
    (∑ s : Fin 3 × Fin (n + 1), (pair n s).trace) = 1 - (n + 2 : ℤ) ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  change (∑ a : Fin (n + 1), (xy n a).trace) +
    (∑ a : Fin (n + 1), (zy n a).trace) +
    (∑ a : Fin (n + 1), (xz n a).trace) = _
  simp only [xy_trace, zy_trace, xz_trace, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h := sum_fin_twice_succ (n + 1)
  rw [← Finset.mul_sum] at h
  simp only [Nat.cast_add, Nat.cast_one] at h ⊢
  calc
    _ = -(2 * ∑ a : Fin (n + 1), ((a : ℤ) + 1)) - (n + 1) := by ring
    _ = _ := by rw [h]; ring

theorem xy_contract_zero (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (xy n a).contract 0 (MvPolynomial.monomial (degree A B C) 1) =
      if A = a ∧ B = 0 ∧ C = n - a then
        -((a : ℤ) + 1) • MvPolynomial.monomial (degree (a + 1) 0 (n - a)) 1 else 0 := by
  simp [WedgePair.contract_eq, xy, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem xy_contract_one (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (xy n a).contract 1 (MvPolynomial.monomial (degree A B C) 1) =
      if A = a ∧ B = 0 ∧ C = n - a then
        -((a : ℤ) + 1) • MvPolynomial.monomial (degree a 1 (n - a)) 1 else 0 := by
  simp [WedgePair.contract_eq, xy, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem xy_contract_two (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (xy n a).contract 2 (MvPolynomial.monomial (degree A B C) 1) =
      if A = a + 1 ∧ B = 0 ∧ C + 1 = n - a then
        -((a : ℤ) + 1) • MvPolynomial.monomial (degree (a + 1) 0 (n - a)) 1 else 0 := by
  simp [WedgePair.contract_eq, xy, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem zy_contract_zero (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (zy n a).contract 0 (MvPolynomial.monomial (degree A B C) 1) =
      if A + 1 = n - a ∧ B = 0 ∧ C = a + 1 then
        -((a : ℤ) + 1) • MvPolynomial.monomial (degree (n - a) 0 (a + 1)) 1 else 0 := by
  simp [WedgePair.contract_eq, zy, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem zy_contract_one (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (zy n a).contract 1 (MvPolynomial.monomial (degree A B C) 1) =
      if A = n - a ∧ B = 0 ∧ C = a then
        -((a : ℤ) + 1) • MvPolynomial.monomial (degree (n - a) 1 a) 1 else 0 := by
  simp [WedgePair.contract_eq, zy, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem zy_contract_two (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (zy n a).contract 2 (MvPolynomial.monomial (degree A B C) 1) =
      if A = n - a ∧ B = 0 ∧ C = a then
        -((a : ℤ) + 1) • MvPolynomial.monomial (degree (n - a) 0 (a + 1)) 1 else 0 := by
  simp [WedgePair.contract_eq, zy, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem xz_contract_zero (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (xz n a).contract 0 (MvPolynomial.monomial (degree A B C) 1) =
      if A = a ∧ B = 0 ∧ C = n - a then
        -MvPolynomial.monomial (degree (a + 1) 0 (n - a)) 1 else 0 := by
  simp [WedgePair.contract_eq, xz, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

theorem xz_contract_one (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (xz n a).contract 1 (MvPolynomial.monomial (degree A B C) 1) = 0 := by
  simp [WedgePair.contract_eq, xz, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]

theorem xz_contract_two (n : ℕ) (a : Fin (n + 1)) (A B C : ℕ) :
    (xz n a).contract 2 (MvPolynomial.monomial (degree A B C) 1) =
      if A = a ∧ B = 0 ∧ C = n - a then
        -MvPolynomial.monomial (degree a 0 (n - a + 1)) 1 else 0 := by
  simp [WedgePair.contract_eq, xz, rowCoeff_apply, bracketRow_apply, X_mul_monomial_one]
  split_ifs <;> ring

private theorem sum_match {M : Type*} [AddCommMonoid M] (n A C : ℕ) (h : A + C = n)
    (f : ℕ → M) :
    (∑ a : Fin (n + 1), if A = a ∧ C = n - a then f a else 0) = f A := by
  have hA : A < n + 1 := by omega
  rw [Finset.sum_eq_single (⟨A, hA⟩ : Fin (n + 1))]
  · simp [show n - A = C by omega]
  · intro a _ ha
    have hne : A ≠ a := fun h => ha (Fin.ext h.symm)
    simp [hne]
  · intro ha
    exact (ha (Finset.mem_univ _)).elim

private theorem sum_match' {M : Type*} [AddCommMonoid M] (n A C : ℕ) (h : A + C = n)
    (f : ℕ → M) :
    (∑ a : Fin (n + 1), if C = n - a ∧ A = a then f a else 0) = f A := by
  simpa only [and_comm] using sum_match n A C h f

private theorem sum_match_succ {M : Type*} [AddCommMonoid M]
    (n A C : ℕ) (h : A + C = n) (f : ℕ → M) :
    (∑ a : Fin (n + 1), if A = a + 1 ∧ C + 1 = n - a then f a else 0) =
      if A = 0 then 0 else f (A - 1) := by
  by_cases hA : A = 0
  · simp [hA]
  · rw [if_neg hA]
    have hA' : A - 1 < n + 1 := by omega
    rw [Finset.sum_eq_single (⟨A - 1, hA'⟩ : Fin (n + 1))]
    · simp [show A - 1 + 1 = A by omega, show n - (A - 1) = C + 1 by omega]
    · intro a _ ha
      have hne : A ≠ (a : ℕ) + 1 := by
        intro h'
        apply ha
        apply Fin.ext
        change (a : ℕ) = A - 1
        omega
      simp [hne]
    · intro ha
      exact (ha (Finset.mem_univ _)).elim

private theorem sum_match_succ' {M : Type*} [AddCommMonoid M]
    (n A C : ℕ) (h : A + C = n) (f : ℕ → M) :
    (∑ a : Fin (n + 1), if C + 1 = n - a ∧ A = a + 1 then f a else 0) =
      if A = 0 then 0 else f (A - 1) := by
  simpa only [and_comm] using sum_match_succ n A C h f

/-- The complete contraction is `-(n+2)` times multiplication on contexts
containing no `y`, and zero on the remaining degree-`n` contexts. -/
theorem sum_contract (n A B C : ℕ) (h : A + B + C = n) (u : Fin 3) :
    (∑ s : Fin 3 × Fin (n + 1),
      (pair n s).contract u (MvPolynomial.monomial (degree A B C) 1)) =
      if B = 0 then -(n + 2 : ℤ) •
        (MvPolynomial.X u * MvPolynomial.monomial (degree A B C) 1) else 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  change (∑ a : Fin (n + 1), (xy n a).contract u _) +
    (∑ a : Fin (n + 1), (zy n a).contract u _) +
    (∑ a : Fin (n + 1), (xz n a).contract u _) = _
  by_cases hB : B = 0
  · subst B
    simp only [Nat.add_zero] at h
    have h' : C + A = n := by omega
    have hAC : n - A = C := by omega
    have hCA : n - C = A := by omega
    fin_cases u
    · simp only [Fin.reduceFinMk, xy_contract_zero, zy_contract_zero, xz_contract_zero,
        true_and, if_true]
      rw [sum_match n A C h (fun a => -((a : ℤ) + 1) •
          MvPolynomial.monomial (degree (a + 1) 0 (n - a)) (1 : ℤ)),
        sum_match_succ' n C A h' (fun a => -((a : ℤ) + 1) •
          MvPolynomial.monomial (degree (n - a) 0 (a + 1)) (1 : ℤ)),
        sum_match n A C h (fun a =>
          -MvPolynomial.monomial (degree (a + 1) 0 (n - a)) (1 : ℤ))]
      rw [X_mul_monomial_one, single_zero_add_degree]
      by_cases hC : C = 0
      · rw [if_pos hC, hAC, hC]
        have hn : n = A := by omega
        rw [hn]
        simp only [add_zero, zsmul_eq_mul, Int.cast_neg, Int.cast_add,
          Int.cast_natCast, Int.cast_ofNat]
        ring
      · have hC' : C - 1 + 1 = C := by omega
        have hsub : n - (C - 1) = A + 1 := by omega
        rw [if_neg hC, hsub, hC', hAC]
        have hcast : ((C - 1 : ℕ) : ℤ) + 1 = C := by exact_mod_cast hC'
        rw [hcast]
        have hn : (n : ℤ) = A + C := by exact_mod_cast h.symm
        rw [hn]
        simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
        ring
    · simp only [Fin.reduceFinMk, xy_contract_one, zy_contract_one, xz_contract_one, true_and, if_true,
        Finset.sum_const_zero, add_zero]
      rw [sum_match n A C h (fun a => -((a : ℤ) + 1) •
          MvPolynomial.monomial (degree a 1 (n - a)) (1 : ℤ)),
        sum_match' n C A h' (fun a => -((a : ℤ) + 1) •
          MvPolynomial.monomial (degree (n - a) 1 a) (1 : ℤ)), hAC, hCA,
        X_mul_monomial_one, single_one_add_degree]
      have hn : (n : ℤ) = A + C := by exact_mod_cast h.symm
      rw [hn]
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      ring
    · simp only [Fin.reduceFinMk, xy_contract_two, zy_contract_two, xz_contract_two,
        true_and, if_true]
      rw [sum_match_succ n A C h (fun a => -((a : ℤ) + 1) •
          MvPolynomial.monomial (degree (a + 1) 0 (n - a)) (1 : ℤ)),
        sum_match' n C A h' (fun a => -((a : ℤ) + 1) •
          MvPolynomial.monomial (degree (n - a) 0 (a + 1)) (1 : ℤ)),
        sum_match n A C h (fun a =>
          -MvPolynomial.monomial (degree a 0 (n - a + 1)) (1 : ℤ)),
        X_mul_monomial_one, single_two_add_degree]
      by_cases hA : A = 0
      · rw [if_pos hA, hAC, hCA, hA]
        have hn : n = C := by omega
        rw [hn]
        simp only [zero_add, zsmul_eq_mul, Int.cast_neg, Int.cast_add,
          Int.cast_natCast, Int.cast_ofNat]
        ring
      · have hA' : A - 1 + 1 = A := by omega
        have hsub : n - (A - 1) = C + 1 := by omega
        rw [if_neg hA, hsub, hA', hAC, hCA]
        have hcast : ((A - 1 : ℕ) : ℤ) + 1 = A := by exact_mod_cast hA'
        rw [hcast]
        have hn : (n : ℤ) = A + C := by exact_mod_cast h.symm
        rw [hn]
        simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
        ring
  · fin_cases u <;>
      simp [xy_contract_zero, xy_contract_one, xy_contract_two,
        zy_contract_zero, zy_contract_one, zy_contract_two,
        xz_contract_zero, xz_contract_one, xz_contract_two, hB]

theorem sum_contract_monomial (n : ℕ) (d : Fin 3 →₀ ℕ)
    (hd : d.sum (fun _ m => m) = n) (u : Fin 3) :
    (∑ s : Fin 3 × Fin (n + 1), (pair n s).contract u (MvPolynomial.monomial d 1)) =
      if d 1 = 0 then -(n + 2 : ℤ) • (MvPolynomial.X u * MvPolynomial.monomial d 1) else 0 := by
  have hdegree : d 0 + d 1 + d 2 = n := by
    simpa only [degree_sum] using (congrArg (fun d => d.sum (fun _ m => m)) (eq_degree d)).symm.trans hd
  convert sum_contract n (d 0) (d 1) (d 2) hdegree u using 1 <;> rw [← eq_degree d]

end

end DimTor.Lie.pTor.Seed.RankThree
