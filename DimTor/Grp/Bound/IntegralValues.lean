import DimTor.Grp.Bound.Substitution

/-!
# Integral congruences for the linear substitution

Inverses of the substituted letters are finite geometric sums. Hence the
word evaluated at linear parts remains integral, and congruences between
the input increments hold for the resulting word as well.
-/

namespace DimTor.Grp.Bound

noncomputable section

open Finset

section

variable {R A : Type*} [Ring R] [Ring A] {φ : R →+* A} {k : ℕ} {a b c d : A}

private def Congruent (φ : R →+* A) (k : ℕ) (a b : A) : Prop :=
  ∃ x y z : R, a = φ x ∧ b = φ y ∧ x - y = k • z

private theorem Congruent.one : Congruent φ k 1 1 :=
  ⟨1, 1, 0, (map_one φ).symm, (map_one φ).symm, by rw [sub_self, smul_zero]⟩

private theorem Congruent.add (hab : Congruent φ k a b) (hcd : Congruent φ k c d) :
    Congruent φ k (a + c) (b + d) := by
  obtain ⟨x, y, z, rfl, rfl, hz⟩ := hab
  obtain ⟨u, v, w, rfl, rfl, hw⟩ := hcd
  exact ⟨x + u, y + v, z + w, (map_add _ _ _).symm, (map_add _ _ _).symm,
    by rw [add_sub_add_comm, hz, hw, smul_add]⟩

private theorem Congruent.neg (hab : Congruent φ k a b) : Congruent φ k (-a) (-b) := by
  obtain ⟨x, y, z, rfl, rfl, hz⟩ := hab
  exact ⟨-x, -y, -z, (map_neg _ _).symm, (map_neg _ _).symm,
    by rw [smul_neg, ← hz, neg_sub, neg_sub_neg]⟩

private theorem Congruent.mul (hab : Congruent φ k a b) (hcd : Congruent φ k c d) :
    Congruent φ k (a * c) (b * d) := by
  obtain ⟨x, y, z, rfl, rfl, hz⟩ := hab
  obtain ⟨u, v, w, rfl, rfl, hw⟩ := hcd
  exact ⟨x * u, y * v, z * u + y * w, (map_mul _ _ _).symm, (map_mul _ _ _).symm,
    by rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hz, ← hw,
      sub_mul, mul_sub, sub_add_sub_cancel]⟩

private theorem Congruent.geometric (hab : Congruent φ k a b) (N : ℕ) :
    Congruent φ k (∑ i ∈ range N, a ^ i) (∑ i ∈ range N, b ^ i) := by
  induction N with
  | zero =>
    rw [sum_range_zero, sum_range_zero]
    exact ⟨0, 0, 0, (map_zero φ).symm, (map_zero φ).symm, by rw [sub_self, smul_zero]⟩
  | succ N ih =>
    rw [sum_range_succ', sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    exact (ih.mul hab).add .one

private theorem geometric_inv {N : ℕ} (h : (1 - a) ^ N = 0) (hc : a * c = 1) :
    c = ∑ i ∈ range N, (1 - a) ^ i := by
  have he := geom_sum_mul_neg (1 - a) N
  rw [h, sub_zero, sub_sub_cancel] at he
  calc
    _ = (∑ i ∈ range N, (1 - a) ^ i) * a * c := by rw [he, one_mul]
    _ = _ := by rw [mul_assoc, hc, mul_one]

private theorem Congruent.inv {N : ℕ} (hab : Congruent φ k a b)
    (ha : (1 - a) ^ N = 0) (hb : (1 - b) ^ N = 0) (hc : a * c = 1) (hd : b * d = 1) :
    Congruent φ k c d := by
  rw [geometric_inv ha hc, geometric_inv hb hd, sub_eq_add_neg, sub_eq_add_neg 1 b]
  exact (Congruent.one.add hab.neg).geometric _

end

variable {X ι : Type*}

theorem linearWord_congr (N k : ℕ) (U V : ι → FreeGroup X)
    (h : ∀ i, ∃ t, linearPart (U i) - linearPart (V i) = k • t)
    (W : FreeGroup ι) :
    ∃ t, linearWord N U W - linearWord N V W = k • toCut (FreeGroup X) N t := by
  have hp (W : FreeGroup ι) :
      Congruent (toCut (FreeGroup X) N) k (linearWord N U W) (linearWord N V W) := by
    induction W with
    | C1 => rw [map_one, map_one]; exact .one
    | of i =>
      rw [linearWord_of, linearWord_of, linearValue, linearValue]
      obtain ⟨t, ht⟩ := h i
      exact Congruent.one.add ⟨_, _, t, rfl, rfl, ht⟩
    | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul hy
    | inv_of i hi =>
      apply hi.inv (pow_zero_of_mem (pos_pow _ _) (one_sub_mem (linearWord_near N U _)))
        (pow_zero_of_mem (pos_pow _ _) (one_sub_mem (linearWord_near N V _)))
      · rw [← map_mul, mul_inv_cancel, map_one]
      · rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨x, y, z, hx, hy, hz⟩ := hp W
  exact ⟨z, by rw [hx, hy, ← map_sub, hz, map_nsmul]⟩

end

end DimTor.Grp.Bound
