import DimTor.Grp.pTor.PalindromicWords

/-! # The additive first-order part of a group representation -/

namespace DimTor.Grp.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A G : Type*} [Ring A] [Group G]

def firstOrder (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) : G →* Multiplicative (A ⧸ I ^ 2) where
  toFun g := Multiplicative.ofAdd (Ideal.Quotient.mk (I ^ 2) (f g - 1))
  map_one' := by simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change Ideal.Quotient.mk (I ^ 2) (f (g * h) - 1) =
      Ideal.Quotient.mk (I ^ 2) (f g - 1) + Ideal.Quotient.mk (I ^ 2) (f h - 1)
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have he : f (g * h) - 1 - ((f g - 1) + (f h - 1)) = (f g - 1) * (f h - 1) := by
      rw [map_mul]; noncomm_ring
    rw [he]
    exact mul_mem_ideal_pow I (m := 1) (n := 1)
      (by simpa only [Submodule.pow_one] using hf g)
      (by simpa only [Submodule.pow_one] using hf h)

theorem firstOrder_conjugate (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (a g : G) :
    firstOrder f I hf (a * g * a⁻¹) = firstOrder f I hf g := by
  rw [map_mul, map_mul, map_inv, mul_comm (firstOrder f I hf a), mul_inv_cancel_right]

theorem firstOrder_palindrome (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (xs : List G) :
    (firstOrder f I hf (PalindromicWords.word xs)).toAdd =
      2 • (xs.map (fun x => (firstOrder f I hf x).toAdd)).sum := by
  induction xs with
  | nil => simp [PalindromicWords.word]
  | cons x xs ih =>
    simp only [PalindromicWords.word, map_mul, toAdd_mul, ih,
      List.map_cons, List.sum_cons, smul_add, two_nsmul]
    abel

theorem map_conjugate_sub_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (a g : G) :
    (f (a * g * a⁻¹) - 1) - (f g - 1) ∈ I ^ 2 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]
  exact congrArg Multiplicative.toAdd (firstOrder_conjugate f I hf a g)

theorem palindrome_power_firstOrder (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (x y z : G) (k : ℕ) :
    f (PalindromicWords.word [x, y⁻¹, z⁻¹] ^ k) - 1 -
      (2 * k) • ((f x - 1) - (f y - 1) - (f z - 1)) ∈ I ^ 2 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_nsmul, map_sub, map_sub, sub_eq_zero]
  change (firstOrder f I hf (PalindromicWords.word [x, y⁻¹, z⁻¹] ^ k)).toAdd = _
  rw [map_pow, toAdd_pow, firstOrder_palindrome]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_inv,
    toAdd_inv, add_zero, smul_smul, Nat.mul_comm k 2]
  simp only [firstOrder, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_sub]
  congr 1
  abel

end

end DimTor.Grp.pTor
