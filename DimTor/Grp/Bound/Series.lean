import DimTor.Grp.Bound.Products
import DimTor.Grp.Bound.Logarithm

/-! # Exponentials and logarithms in filtered algebras -/

namespace DimTor.Grp.Bound

noncomputable section

open Finset
open IsNilpotent (exp exp_add_of_commute)

variable {A G : Type*} [Ring A] [Algebra ℚ A] [Group G]
variable {J : Ideal A} {N : ℕ} {u v : A}

omit [Algebra ℚ A] in
theorem near_mul (hu : u - 1 ∈ J) (hv : v - 1 ∈ J) : u * v - 1 ∈ J := by
  have h := J.mul_mem_left u hv
  rw [mul_sub, mul_one] at h
  simpa only [sub_add_sub_cancel] using J.add_mem h hu

theorem logN_mem (hu : u - 1 ∈ J) (n : ℕ) : logN n u ∈ J := by
  refine J.sum_mem fun i _ => ideal_smul ?_ _
  rw [pow_succ]
  exact J.mul_mem_left _ (by simpa only [neg_sub] using J.neg_mem hu)

omit [Algebra ℚ A] in
theorem one_sub_mem (hu : u - 1 ∈ J) : 1 - u ∈ J := by
  simpa only [neg_sub] using J.neg_mem hu

theorem expN_sub_one_mem (hu : u ∈ J) (n : ℕ) : expN n u - 1 ∈ J := by
  rw [expN, sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  refine J.sum_mem fun i _ => ideal_smul ?_ _
  rw [pow_succ]
  exact J.mul_mem_left _ hu

variable [J.IsTwoSided]

omit [Algebra ℚ A] in
theorem pow_zero_of_mem (hJ : J ^ N = ⊥) (hu : u ∈ J) : u ^ N = 0 := by
  have h := ideal_pow_mem hu N
  rwa [hJ, Submodule.mem_bot] at h

omit [Algebra ℚ A] in
theorem nil_of_mem (hJ : J ^ N = ⊥) (hu : u ∈ J) : IsNilpotent u :=
  ⟨N, pow_zero_of_mem hJ hu⟩

theorem exp_logN (hJ : J ^ N = ⊥) (hu : u - 1 ∈ J) : exp (logN N u) = u := by
  rw [← expN_eq (pow_zero_of_mem hJ (logN_mem hu N))]
  exact expN_logN (pow_zero_of_mem hJ (one_sub_mem hu))

/-- The two logarithms of commuting elements add, in particular on different
factors of a direct product of groups. -/
theorem logN_mul (hJ : J ^ N = ⊥) (hu : u - 1 ∈ J) (hv : v - 1 ∈ J)
    (h : Commute u v) : logN N (u * v) = logN N u + logN N v := by
  have huv := near_mul hu hv
  have h₁ := nil_of_mem hJ (logN_mem hu N)
  have h₂ := nil_of_mem hJ (logN_mem hv N)
  have hc := commute_logN (commute_logN h.symm N).symm N
  have hmul : Commute (logN N (u * v)) (logN N u + logN N v) := by
    have hu' := (Commute.refl u).mul_right h
    have hv' := h.symm.mul_right (Commute.refl v)
    exact (commute_logN (commute_logN hu' N).symm N).add_right
      (commute_logN (commute_logN hv' N).symm N)
  apply exp_inj_of_commute hmul (nil_of_mem hJ (logN_mem huv _)) (hc.isNilpotent_add h₁ h₂)
  rw [exp_add_of_commute hc h₁ h₂, exp_logN hJ huv, exp_logN hJ hu, exp_logN hJ hv]

variable {f : G → A}

theorem Filtered.log (hf : Filtered J f) (n : ℕ) : Filtered J (fun g => logN n (f g)) := by
  unfold logN
  exact Filtered.sum (f := fun (i : ℕ) (g : G) => (-(↑(i + 1 : ℕ) : ℚ)⁻¹) • (1 - f g) ^ (i + 1))
    (fun i _ => ((Filtered.one.sub hf).pow (i + 1)).smul _)

theorem Filtered.exp (hf : Filtered J f) (n : ℕ) : Filtered J (fun g => expN n (f g)) := by
  unfold expN
  exact Filtered.sum (J := J) (s := range (n + 1))
    (f := fun (i : ℕ) (g : G) => (i.factorial : ℚ)⁻¹ • f g ^ i)
    (fun i _ => (hf.pow i).smul _)

theorem GroupLike.eval_exp {P : MonoidAlgebra ℚ G} (hP : GroupLike N P)
    (hJ : J ^ N = ⊥) (hf : Filtered J f) (n : ℕ) :
    extend ℚ (fun g => expN n (f g)) P = expN n (extend ℚ f P) := by
  unfold expN
  rw [extend_sum (range (n + 1)) (fun (i : ℕ) (g : G) => (i.factorial : ℚ)⁻¹ • f g ^ i)]
  refine sum_congr rfl fun i _ => ?_
  rw [extend_smul, LinearMap.smul_apply, hP.eval_pow hJ hf]

end

end DimTor.Grp.Bound
