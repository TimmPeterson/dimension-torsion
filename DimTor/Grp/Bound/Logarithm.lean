import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.Ring

/-!
# Logarithms in nilpotent ideals

We first check the inverse identity in a single polynomial variable over ℚ.
Evaluation then works in an arbitrary associative ℚ-algebra.
-/

namespace DimTor.Grp.Bound

noncomputable section

open Finset
open IsNilpotent (exp exp_eq_sum exp_add_of_commute)

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The logarithm expanded in powers of `1 - u`. -/
def logN (n : ℕ) (u : A) :=
  ∑ i ∈ range n, (-(↑(i + 1 : ℕ) : ℚ)⁻¹) • (1 - u) ^ (i + 1)

/-- The exponential through degree `n`, also used before passing to the quotient. -/
def expN (n : ℕ) (x : A) :=
  ∑ i ∈ range (n + 1), (i.factorial : ℚ)⁻¹ • x ^ i

theorem expN_eq {n : ℕ} {x : A} (h : x ^ n = 0) : expN n x = exp x :=
  (exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ n) h)).symm

theorem map_logN {B : Type*} [Ring B] [Algebra ℚ B] {F : Type*}
    [FunLike F A B] [RingHomClass F A B] (f : F) (n : ℕ) (u : A) :
    f (logN n u) = logN n (f u) := by
  simp only [logN, map_sum, map_rat_smul, map_pow, map_sub, map_one]

theorem map_expN {B : Type*} [Ring B] [Algebra ℚ B] {F : Type*}
    [FunLike F A B] [RingHomClass F A B] (f : F) (n : ℕ) (x : A) :
    f (expN n x) = expN n (f x) := by
  simp only [expN, map_sum, map_rat_smul, map_pow]

@[simp] theorem logN_one (n : ℕ) : logN n (1 : A) = 0 := by
  simp [logN]

@[simp] theorem expN_zero (n : ℕ) : expN n (0 : A) = 1 := by
  rw [expN, sum_range_succ']
  simp

section Polynomial

open Polynomial

private def L (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range n, C (-(↑(i + 1 : ℕ) : ℚ)⁻¹) * X ^ (i + 1)

private def E (n : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ range n, C (i.factorial : ℚ)⁻¹ * p ^ i

private theorem derivative_L (n : ℕ) :
    (1 - X) * derivative (L n) = X ^ n - 1 := by
  rw [L, derivative_sum, mul_sum, ← geom_sum_mul X n, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc (C _), ← C_mul]
  have h : (↑(i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [neg_mul, inv_mul_cancel₀ h, map_neg, map_one]
  ring

private theorem derivative_E (n : ℕ) (p : ℚ[X]) :
    derivative (E (n + 1) p) = E n p * derivative p := by
  rw [E, sum_range_succ', derivative_add, pow_zero, mul_one, derivative_C, add_zero,
    derivative_sum, E, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul, derivative_pow, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, ← C_mul]
  congr 3
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h : (↑(i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

private theorem constant_L (n : ℕ) : constantCoeff (L n) = 0 := by
  simp [L]

private theorem solution {n : ℕ} {p : ℚ[X]} (hp : constantCoeff p = 0)
    (hd : X ^ n ∣ (1 - X) * derivative p + p) : X ^ (n + 1) ∣ p := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro i
  induction i with
  | zero => exact fun _ => hp
  | succ i ih =>
    intro hi
    have h := hd i (by omega)
    have h0 := ih (by omega)
    have h₁ : (X * derivative p).coeff i = 0 := by
      cases i with
      | zero => exact coeff_X_mul_zero _
      | succ i => rw [coeff_X_mul, coeff_derivative, h0, zero_mul]
    rw [sub_mul, one_mul, coeff_add, coeff_sub, h₁, h0, add_zero, sub_zero, coeff_derivative] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)

private theorem exp_log_poly (n : ℕ) : X ^ (n + 1) ∣ E (n + 1) (L n) - (1 - X) := by
  apply solution
  · rw [E, sum_range_succ']
    simp only [map_sub, map_add, map_sum, map_mul, map_pow, constant_L]
    simp
  · have hL : X ∣ L n := X_dvd_iff.mpr (constant_L n)
    have he : E (n + 1) (L n) = E n (L n) + C (n.factorial : ℚ)⁻¹ * L n ^ n :=
      sum_range_succ _ _
    have hid : (1 - X) * derivative (E (n + 1) (L n) - (1 - X)) +
        (E (n + 1) (L n) - (1 - X)) =
        E n (L n) * X ^ n + C (n.factorial : ℚ)⁻¹ * L n ^ n := by
      rw [derivative_sub, derivative_E, derivative_sub, derivative_one, derivative_X, he,
        mul_sub, mul_left_comm (1 - X) (E n (L n)), derivative_L]
      ring
    rw [hid]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hL n) _)

/-- Finite polynomial identity for any nilpotent increment. -/
theorem expN_logN {n : ℕ} {u : A} (hu : (1 - u) ^ n = 0) : expN n (logN n u) = u := by
  obtain ⟨p, hp⟩ := exp_log_poly n
  have h := congrArg (aeval (1 - u)) hp
  have hl : aeval (1 - u) (L n) = logN n u := by
    simp only [L, logN, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  rw [map_sub, map_mul, map_pow, aeval_X, pow_succ, hu, zero_mul, zero_mul, map_sub,
    map_one, aeval_X, sub_sub_cancel, sub_eq_zero] at h
  simpa only [E, map_sum, map_mul, aeval_C, map_pow, hl, ← Algebra.smul_def, expN] using h

end Polynomial

theorem commute_logN {x y : A} (h : Commute x y) (n : ℕ) : Commute x (logN n y) :=
  Commute.sum_right _ _ _ fun _ _ => (((Commute.one_right x).sub_right h).pow_right _).smul_right _

private theorem eq_zero_of_exp_eq_one {x : A} (hx : IsNilpotent x) (h : exp x = 1) : x = 0 := by
  obtain ⟨n, hn⟩ := hx
  let y := ∑ i ∈ range n, (↑(i + 2).factorial : ℚ)⁻¹ • x ^ (i + 1)
  have hy : IsNilpotent y :=
    Commute.isNilpotent_sum (fun i _ =>
      ((show IsNilpotent x from ⟨n, hn⟩).pow_of_pos (Nat.succ_ne_zero i)).smul _)
      fun i j _ _ => ((Commute.refl x |>.pow_pow (i + 1) (j + 1)).smul_left _).smul_right _
  have he : exp x = (1 + y) * x + 1 := by
    rw [exp_eq_sum (pow_eq_zero_of_le (show n ≤ n + 2 by omega) hn),
      sum_range_succ', sum_range_succ', add_mul, one_mul]
    change _ = x + (∑ i ∈ range n, (↑(i + 2).factorial : ℚ)⁻¹ • x ^ (i + 1)) * x + 1
    rw [sum_mul]
    simp only [smul_mul_assoc, ← pow_succ, Nat.zero_add, pow_one, Nat.factorial_one,
      Nat.cast_one, inv_one, one_smul, Nat.factorial_zero, pow_zero]
    rw [add_comm _ x]
  rw [he, add_eq_right] at h
  exact hy.isUnit_one_add.mul_right_inj.mp (h.trans (mul_zero _).symm)

theorem exp_inj_of_commute {x y : A} (hxy : Commute x y) (hx : IsNilpotent x)
    (hy : IsNilpotent y) (h : exp x = exp y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_exp_eq_one (hxy.isNilpotent_sub hx hy)
  rw [sub_eq_add_neg, exp_add_of_commute hxy.neg_right hx hy.neg, h,
    IsNilpotent.exp_mul_exp_neg_self hy]

theorem exp_nsmul {x : A} (h : IsNilpotent x) (k : ℕ) : exp (k • x) = exp x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_nsmul, one_nsmul, exp_add_of_commute ((Commute.refl x).smul_left k)
      (h.smul k) h, ih, pow_succ]

theorem exp_zsmul_map {G : Type*} [Group G] (f : G →* A) (a : G) {x : A}
    (h : IsNilpotent x) (he : exp x = f a) (k : ℤ) : exp (k • x) = f (a ^ k) := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, exp_nsmul h, he, zpow_natCast, map_pow]
  | negSucc k =>
    have hinv : exp (-x) = f a⁻¹ := by
      calc
        _ = exp (-x) * (f a * f a⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = f a⁻¹ := by rw [← mul_assoc, ← he, IsNilpotent.exp_neg_mul_exp_self h, one_mul]
    rw [negSucc_zsmul, ← smul_neg, exp_nsmul h.neg, hinv, zpow_negSucc, ← inv_pow, map_pow]

end

end DimTor.Grp.Bound
