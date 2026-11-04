import DimTor.Grp.pTor.LeadingTerm

/-! # Raising a leading-term comparison by a scalar

If a fixed multiple of each input difference has augmentation degree two,
the same multiple raises every leading-term error by one degree.
-/

namespace DimTor.Grp.pTor

open DimTor.Lie.pTor
open scoped commutatorElement

variable {A G X : Type*} [Ring A] [Group G]

theorem scaled_map_commutator_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (e : ℕ) {m n : ℕ} {x y : G}
    (hx : e • (f x - 1) ∈ I ^ m) (hy : f y - 1 ∈ I ^ n) :
    e • (f ⁅x, y⁆ - 1) ∈ I ^ (m + n) := by
  rw [map_commutator_sub_one, ← smul_mul_assoc, ← smul_mul_assoc, smul_sub]
  apply (I ^ (m + n)).mul_mem_right
  apply (I ^ (m + n)).mul_mem_right
  apply Ideal.sub_mem
  · simpa only [smul_mul_assoc] using mul_mem_ideal_pow I hx hy
  · simpa only [mul_smul_comm, Nat.add_comm] using mul_mem_ideal_pow I hy hx

theorem scaled_map_word_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (e : ℕ)
    (he : ∀ i, e • (f (g i) - 1) ∈ I ^ 2) (t : FreeMagma X) :
    e • (f (Words.eval g t) - 1) ∈ I ^ (t.length + 1) := by
  induction t using FreeMagma.rec with
  | of i => exact he i
  | mul s t hs ht =>
    have hdeg : f (Words.eval g t) - 1 ∈ I ^ t.length := by
      simpa only [Words.weight_one] using Words.map_eval_sub_one_mem f I g (fun _ => 1)
        (fun i => by simpa only [Submodule.pow_one] using hf (g i)) t
    simpa only [FreeMagma.length, Words.eval, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      scaled_map_commutator_mem f I e hs hdeg

theorem scaled_lie_word_mem (I : Ideal A) [I.IsTwoSided] (f : X → A)
    (hf : ∀ i, f i ∈ I) (e : ℕ) (he : ∀ i, e • f i ∈ I ^ 2) (t : FreeMagma X) :
    e • Dynkin.eval f t ∈ I ^ (t.length + 1) := by
  induction t using FreeMagma.rec with
  | of i => exact he i
  | mul s t hs ht =>
    rw [Dynkin.eval, ← nsmul_lie]
    simpa only [FreeMagma.length, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      lie_mem_ideal_pow I hs (lie_word_mem_ideal_pow I f hf t)

theorem scaled_map_commutator_sub_lie_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (e : ℕ) {m n : ℕ} {x y : G}
    (hx : e • (f x - 1) ∈ I ^ (m + 1)) (hy : f y - 1 ∈ I ^ n) :
    e • (f ⁅x, y⁆ - 1 - ⁅f x - 1, f y - 1⁆) ∈ I ^ (m + n + 2) := by
  let B := ⁅f x - 1, f y - 1⁆
  have hB : e • B ∈ I ^ (m + n + 1) := by
    rw [← nsmul_lie]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using lie_mem_ideal_pow I hx hy
  have hmul (z : G) : (e • B) * (f z - 1) ∈ I ^ (m + n + 2) := by
    simpa only [Nat.add_assoc] using mul_mem_ideal_pow I hB
      (show f z - 1 ∈ I ^ 1 by simpa only [Submodule.pow_one] using hf z)
  rw [smul_sub, map_commutator_sub_one, ← smul_mul_assoc, ← smul_mul_assoc]
  change (e • B) * f x⁻¹ * f y⁻¹ - e • B ∈ _
  have h := (I ^ (m + n + 2)).add_mem
    ((I ^ (m + n + 2)).mul_mem_right (f y⁻¹) (hmul x⁻¹)) (hmul y⁻¹)
  convert h using 1
  noncomm_ring

theorem scaled_lie_sub_lie_mem (I : Ideal A) [I.IsTwoSided]
    (e : ℕ) {m n : ℕ} {x y u v : A}
    (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) (hu : u ∈ I ^ m) (hv : v ∈ I ^ n)
    (hxu : e • (x - u) ∈ I ^ (m + 2)) (hyv : e • (y - v) ∈ I ^ (n + 2)) :
    e • (⁅x, y⁆ - ⁅u, v⁆) ∈ I ^ (m + n + 2) := by
  have he : e • (⁅x, y⁆ - ⁅u, v⁆) =
      (e • (x - u)) * y + u * (e • (y - v)) -
        ((e • (y - v)) * x + v * (e • (x - u))) := by
    simp only [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm,
      ← smul_add, ← smul_sub]
    congr 1
    noncomm_ring
  rw [he]
  apply Ideal.sub_mem <;> apply Ideal.add_mem
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using mul_mem_ideal_pow I hxu hy
  · simpa only [Nat.add_assoc] using mul_mem_ideal_pow I hu hyv
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using mul_mem_ideal_pow I hyv hx
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using mul_mem_ideal_pow I hv hxu

theorem scaled_map_word_sub_lie_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (e : ℕ)
    (he : ∀ i, e • (f (g i) - 1) ∈ I ^ 2) (t : FreeMagma X) :
    e • (f (Words.eval g t) - 1 - Dynkin.eval (fun i => f (g i) - 1) t) ∈
      I ^ (t.length + 2) := by
  have hdeg (s : FreeMagma X) : f (Words.eval g s) - 1 ∈ I ^ s.length := by
    simpa only [Words.weight_one] using Words.map_eval_sub_one_mem f I g (fun _ => 1)
      (fun i => by simpa only [Submodule.pow_one] using hf (g i)) s
  have hlie (s : FreeMagma X) := lie_word_mem_ideal_pow I (fun i => f (g i) - 1)
    (fun i => hf (g i)) s
  induction t using FreeMagma.rec with
  | of i => simp only [Words.eval, Dynkin.eval, sub_self, smul_zero, Submodule.zero_mem]
  | mul s t hs ht =>
    have ha := scaled_map_commutator_sub_lie_mem f I hf e
      (scaled_map_word_mem f I hf g e he s) (hdeg t)
    have hb := scaled_lie_sub_lie_mem I e (hdeg s) (hdeg t) (hlie s) (hlie t) hs ht
    have h := (I ^ (s.length + t.length + 2)).add_mem ha hb
    simpa only [← smul_add, sub_add_sub_cancel, Words.eval, Dynkin.eval, FreeMagma.length] using h

end DimTor.Grp.pTor
