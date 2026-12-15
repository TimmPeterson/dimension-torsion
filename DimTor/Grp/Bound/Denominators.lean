import DimTor.Grp.Bound.Lcm
import DimTor.Grp.Bound.LogWord

/-!
# Integrality of the exponential of a sum of logarithms

Group the terms by lists of degrees in the logarithms. A product vanishes
modulo `I^(s+1)` if its total degree exceeds `s`. For all remaining products,
`denominator_dvd` shows that their rational coefficients are integers.
-/

namespace DimTor.Grp.Bound

noncomputable section

open Finset
open MonoidAlgebra (of)

variable {G ι : Type*} [Group G] [Fintype ι]

private def block (g : G) (z : ℤ) (i : ℕ) : MonoidAlgebra ℤ G :=
  (-z) • (1 - of ℤ G g) ^ (i + 1)

private theorem block_mem (g : G) (z : ℤ) (i : ℕ) :
    block g z i ∈ augmentationIdeal ℤ G ^ (i + 1) :=
  (augmentationIdeal ℤ G ^ (i + 1)).toAddSubgroup.zsmul_mem
    (ideal_pow_mem (one_sub_mem (of_sub_one_mem_augmentationIdeal ℤ G g)) (i + 1)) _

private def terms (N : ℕ) (z : ι → ℤ) (g : ι → G) : MonoidAlgebra ℚ G :=
  ∑ a, ∑ i ∈ range N, (↑(i + 1 : ℕ) : ℚ)⁻¹ • ratMap G (block (g a) (z a) i)

private theorem logSum_eq (N m : ℕ) (z : ι → ℤ) (g : ι → G) :
    logSum N m z (fun i => of ℚ G (g i)) = (m : ℚ) • terms N z g := by
  unfold logSum terms logN
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold block
  rw [map_zsmul, map_pow, map_sub, map_one, ratMap_of, neg_smul, neg_smul,
    smul_neg, smul_neg, Int.cast_smul_eq_zsmul, smul_comm]

private def scale (m k : ℕ) (l : List ℕ) : ℚ :=
  (m : ℚ) ^ k / ((k.factorial : ℚ) * l.prod)

private theorem scale_cons (m k i : ℕ) (l : List ℕ) :
    scale m k (i :: l) = scale m k l * (i : ℚ)⁻¹ := by
  simp only [scale, List.prod_cons, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem scale_int {s : ℕ} {l : List ℕ} (hp : ∀ i ∈ l, 0 < i) (hs : l.sum ≤ s) :
    ∃ a : ℕ, scale (bound s) l.length l = (a : ℚ) := by
  refine ⟨bound s ^ l.length / (l.length.factorial * l.prod), ?_⟩
  rw [Nat.cast_div_charZero (denominator_dvd l hp hs), Nat.cast_mul, Nat.cast_pow]
  rfl

/-- The list records the degrees already selected from the logarithms.
The integral partial product can have arbitrary noncommuting factors. -/
private theorem integral_partial (s N K : ℕ) (z : ι → ℤ) (g : ι → G)
    (k : ℕ) (l : List ℕ) (hl : k + l.length = K) (hp : ∀ i ∈ l, 0 < i)
    (y : MonoidAlgebra ℤ G) (hy : y ∈ augmentationIdeal ℤ G ^ l.sum) :
    IntegralMod (s + 1) (scale (bound s) K l • (ratMap G y * terms N z g ^ k)) := by
  induction k generalizing y l with
  | zero =>
    rw [pow_zero, mul_one]
    rcases le_or_gt l.sum s with hs | hs
    · rw [Nat.zero_add] at hl
      subst K
      obtain ⟨a, ha⟩ := scale_int hp hs
      rw [ha, Nat.cast_smul_eq_nsmul, ← map_nsmul]
      exact IntegralMod.of_int _
    · have h := (red_zero G (s + 1)).mpr
        ((augmentationIdeal ℚ G).pow_le_pow_right hs (ratMap_mem hy))
      exact ⟨0, by rw [map_smul, h, smul_zero, map_zero]⟩
  | succ k ih =>
    rw [pow_succ', ← mul_assoc]
    unfold terms
    rw [mul_sum, sum_mul, Finset.smul_sum]
    refine IntegralMod.sum _ _ fun a _ => ?_
    rw [mul_sum, sum_mul, Finset.smul_sum]
    refine IntegralMod.sum _ _ fun i _ => ?_
    have hprod := ideal_mul_pow hy (block_mem (g a) (z a) i)
    have hsum : ((i + 1) :: l).sum = l.sum + (i + 1) := by rw [List.sum_cons, Nat.add_comm]
    have h := ih ((i + 1) :: l) (by simp only [List.length_cons]; omega)
      (by simp only [List.forall_mem_cons]; exact ⟨Nat.succ_pos _, hp⟩)
      (y * block (g a) (z a) i) (by rw [hsum]; exact hprod)
    rw [map_mul, scale_cons, mul_smul] at h
    rw [mul_smul_comm, smul_mul_assoc]
    exact h

theorem series_integral (s N : ℕ) (z : ι → ℤ) (g : ι → G) :
    IntegralMod (s + 1) (series N (bound s) z g) := by
  unfold series expN
  rw [logSum_eq]
  refine IntegralMod.sum _ _ fun k _ => ?_
  have h := integral_partial s N k z g k [] rfl (by simp) 1
    (by simp [Submodule.pow_zero, Ideal.one_eq_top])
  rw [smul_pow, smul_smul, mul_comm, ← div_eq_mul_inv]
  simpa only [scale, List.prod_nil, Nat.cast_one, mul_one, map_one, one_mul] using h

end

end DimTor.Grp.Bound
