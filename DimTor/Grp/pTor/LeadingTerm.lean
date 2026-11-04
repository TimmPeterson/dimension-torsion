import DimTor.Grp.pTor.Words

/-! # The leading associative term of a group commutator -/

namespace DimTor.Grp.pTor

open DimTor.Lie.pTor
open scoped commutatorElement

variable {A G X : Type*} [Ring A] [Group G]

theorem mul_mem_ideal_pow (I : Ideal A) [I.IsTwoSided] {m n : ℕ} {x y : A}
    (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) : x * y ∈ I ^ (m + n) := by
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul hx hy

theorem lie_mem_ideal_pow (I : Ideal A) [I.IsTwoSided] {m n : ℕ} {x y : A}
    (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) : ⁅x, y⁆ ∈ I ^ (m + n) := by
  apply Ideal.sub_mem
  · exact mul_mem_ideal_pow I hx hy
  · simpa only [Nat.add_comm] using mul_mem_ideal_pow I hy hx

theorem map_commutator_sub_one_sub_lie_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) {m n : ℕ} {x y : G}
    (hx : f x - 1 ∈ I ^ m) (hy : f y - 1 ∈ I ^ n) :
    f ⁅x, y⁆ - 1 - ⁅f x - 1, f y - 1⁆ ∈ I ^ (m + n + 1) := by
  let B := (f x - 1) * (f y - 1) - (f y - 1) * (f x - 1)
  have hB : B ∈ I ^ (m + n) := lie_mem_ideal_pow I hx hy
  have hmul (g : G) : B * (f g - 1) ∈ I ^ (m + n + 1) :=
    mul_mem_ideal_pow I hB (by simpa only [Submodule.pow_one] using hf g)
  rw [map_commutator_sub_one]
  change B * f x⁻¹ * f y⁻¹ - B ∈ _
  have he : B * f x⁻¹ * f y⁻¹ - B =
      B * (f x⁻¹ - 1) * f y⁻¹ + B * (f y⁻¹ - 1) := by noncomm_ring
  rw [he]
  exact (I ^ (m + n + 1)).add_mem
    ((I ^ (m + n + 1)).mul_mem_right _ (hmul x⁻¹)) (hmul y⁻¹)

theorem lie_sub_lie_mem_ideal_pow (I : Ideal A) [I.IsTwoSided]
    {m n : ℕ} {x y u v : A}
    (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) (hu : u ∈ I ^ m) (hv : v ∈ I ^ n)
    (hxu : x - u ∈ I ^ (m + 1)) (hyv : y - v ∈ I ^ (n + 1)) :
    ⁅x, y⁆ - ⁅u, v⁆ ∈ I ^ (m + n + 1) := by
  have he : ⁅x, y⁆ - ⁅u, v⁆ =
      (x - u) * y + u * (y - v) - ((y - v) * x + v * (x - u)) := by
    simp only [LieRing.of_associative_ring_bracket]
    noncomm_ring
  rw [he]
  apply Ideal.sub_mem <;> apply Ideal.add_mem
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      mul_mem_ideal_pow I hxu hy
  · simpa only [Nat.add_assoc] using mul_mem_ideal_pow I hu hyv
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      mul_mem_ideal_pow I hyv hx
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      mul_mem_ideal_pow I hv hxu

theorem lie_word_mem_ideal_pow (I : Ideal A) [I.IsTwoSided] (f : X → A)
    (hf : ∀ x, f x ∈ I) (t : FreeMagma X) : Dynkin.eval f t ∈ I ^ t.length := by
  induction t using FreeMagma.rec with
  | of x => simpa only [Dynkin.eval, FreeMagma.length, Submodule.pow_one] using hf x
  | mul s t hs ht => exact lie_mem_ideal_pow I hs ht

/-- Replacing every group input by its difference from one gives the leading Lie polynomial. -/
theorem map_word_sub_one_sub_lie_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (t : FreeMagma X) :
    f (Words.eval g t) - 1 - Dynkin.eval (fun x => f (g x) - 1) t ∈
      I ^ (t.length + 1) := by
  have hdeg (s : FreeMagma X) : f (Words.eval g s) - 1 ∈ I ^ s.length := by
    simpa only [Words.weight_one] using Words.map_eval_sub_one_mem f I g (fun _ => 1)
      (fun x => by simpa only [Submodule.pow_one] using hf (g x)) s
  have hlie (s : FreeMagma X) := lie_word_mem_ideal_pow I (fun x => f (g x) - 1)
    (fun x => hf (g x)) s
  induction t using FreeMagma.rec with
  | of x => simp only [Words.eval, Dynkin.eval, sub_self, Submodule.zero_mem]
  | mul s t hs ht =>
    have ha := map_commutator_sub_one_sub_lie_mem f I hf (hdeg s) (hdeg t)
    have hb := lie_sub_lie_mem_ideal_pow I (hdeg s) (hdeg t) (hlie s) (hlie t) hs ht
    have h := (I ^ (s.length + t.length + 1)).add_mem ha hb
    simpa only [sub_add_sub_cancel, Words.eval, Dynkin.eval, FreeMagma.length] using h

theorem map_inv_sub_one_add_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : G) : (f g⁻¹ - 1) + (f g - 1) ∈ I ^ 2 := by
  have h := (I ^ 2).neg_mem (mul_mem_ideal_pow I
    (show f g - 1 ∈ I ^ 1 by simpa only [Submodule.pow_one] using hf g)
    (show f g⁻¹ - 1 ∈ I ^ 1 by simpa only [Submodule.pow_one] using hf g⁻¹))
  have hmul : f g * f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have he : -((f g - 1) * (f g⁻¹ - 1)) = (f g⁻¹ - 1) + (f g - 1) := by
    calc
      _ = - (f g * f g⁻¹) + f g + f g⁻¹ - 1 := by noncomm_ring
      _ = _ := by rw [hmul]; abel
  rwa [he] at h

/-- The next group-commutator term is obtained by multiplying its Lie term by the
negative sum of the two input differences. -/
theorem map_commutator_second_order_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) {m n : ℕ} {x y : G}
    (hx : f x - 1 ∈ I ^ m) (hy : f y - 1 ∈ I ^ n) :
    f ⁅x, y⁆ - 1 - ⁅f x - 1, f y - 1⁆ +
      ⁅f x - 1, f y - 1⁆ * (f x - 1) +
        ⁅f x - 1, f y - 1⁆ * (f y - 1) ∈ I ^ (m + n + 2) := by
  have hxy := mul_mem_ideal_pow I
    (show f x⁻¹ - 1 ∈ I ^ 1 by simpa only [Submodule.pow_one] using hf x⁻¹)
    (show f y⁻¹ - 1 ∈ I ^ 1 by simpa only [Submodule.pow_one] using hf y⁻¹)
  have hs := (I ^ 2).add_mem ((I ^ 2).add_mem
    (map_inv_sub_one_add_mem f I hf x) (map_inv_sub_one_add_mem f I hf y)) hxy
  have he : ((f x⁻¹ - 1) + (f x - 1)) + ((f y⁻¹ - 1) + (f y - 1)) +
      (f x⁻¹ - 1) * (f y⁻¹ - 1) = f x⁻¹ * f y⁻¹ - 1 + (f x - 1) + (f y - 1) := by
    noncomm_ring
  rw [he] at hs
  have h := mul_mem_ideal_pow I (lie_mem_ideal_pow I hx hy) hs
  rw [map_commutator_sub_one]
  convert h using 1
  simp only [LieRing.of_associative_ring_bracket]
  noncomm_ring

end DimTor.Grp.pTor
