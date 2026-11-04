import DimTor.Grp.pTor.QuadraticLog
import DimTor.Lie.pTor.Homogeneous

/-! # The next term of a bracketed group word

The comparison is integral: twice the logarithm is used throughout. The
correction splits into a square at each input and an ordinary Lie polynomial
of one higher degree.
-/

namespace DimTor.Grp.pTor.WordLogarithm

open DimTor.Lie.pTor
open scoped commutatorElement

variable {A G X : Type*} [Ring A] [Group G]

def squareTerm (m : ℕ) (x : A) : A := if m = 1 then x ^ 2 else 0

def correction (f : X → A) : FreeMagma X → A
  | .of i => -(f i) ^ 2
  | .mul s t =>
      ⁅correction f s, Dynkin.eval f t⁆ + ⁅Dynkin.eval f s, correction f t⁆ +
        (if s.length = 1 then ⁅Dynkin.eval f s, ⁅Dynkin.eval f s, Dynkin.eval f t⁆⁆ else 0) +
        (if t.length = 1 then ⁅Dynkin.eval f t, ⁅Dynkin.eval f s, Dynkin.eval f t⁆⁆ else 0)

def squareInsertion (f : X → A) : FreeMagma X → A
  | .of i => (f i) ^ 2
  | .mul s t => ⁅squareInsertion f s, Dynkin.eval f t⁆ + ⁅Dynkin.eval f s, squareInsertion f t⁆

def lieCorrection {L : Type*} [LieRing L] (f : X → L) : FreeMagma X → L
  | .of _ => 0
  | .mul s t =>
      ⁅lieCorrection f s, Dynkin.eval f t⁆ + ⁅Dynkin.eval f s, lieCorrection f t⁆ +
        (if s.length = 1 then ⁅Dynkin.eval f s, ⁅Dynkin.eval f s, Dynkin.eval f t⁆⁆ else 0) +
        (if t.length = 1 then ⁅Dynkin.eval f t, ⁅Dynkin.eval f s, Dynkin.eval f t⁆⁆ else 0)

theorem correction_eq (f : X → A) (t : FreeMagma X) :
    correction f t = lieCorrection f t - squareInsertion f t := by
  induction t using FreeMagma.rec with
  | of i => simp only [correction, lieCorrection, squareInsertion, zero_sub]
  | mul s t hs ht =>
    simp only [correction, lieCorrection, squareInsertion, hs, ht, sub_lie, lie_sub]
    abel

private theorem lie_mem_span {L : Type*} [LieRing L] (f : X → L) {m n : ℕ} {x y : L}
    (hx : x ∈ Submodule.span ℤ (Dynkin.eval f '' {t : FreeMagma X | t.length = m}))
    (hy : y ∈ Submodule.span ℤ (Dynkin.eval f '' {t : FreeMagma X | t.length = n})) :
    ⁅x, y⁆ ∈ Submodule.span ℤ (Dynkin.eval f '' {t : FreeMagma X | t.length = m + n}) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      exact Submodule.subset_span ⟨.mul s t, congrArg₂ (· + ·) hs ht, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

theorem lieCorrection_degree {L : Type*} [LieRing L] (f : X → L) (t : FreeMagma X) :
    lieCorrection f t ∈ Submodule.span ℤ
      (Dynkin.eval f '' {s : FreeMagma X | s.length = t.length + 1}) := by
  have hword (s : FreeMagma X) : Dynkin.eval f s ∈
      Submodule.span ℤ (Dynkin.eval f '' {t : FreeMagma X | t.length = s.length}) :=
    Submodule.subset_span ⟨s, rfl, rfl⟩
  induction t using FreeMagma.rec with
  | of i => exact Submodule.zero_mem _
  | mul s t hs ht =>
    simp only [lieCorrection, FreeMagma.length]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.add_mem
        · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using lie_mem_span f hs (hword t)
        · simpa only [Nat.add_assoc] using lie_mem_span f (hword s) ht
      · split_ifs with h
        · simpa only [h, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            lie_mem_span f (hword s) (lie_mem_span f (hword s) (hword t))
        · exact Submodule.zero_mem _
    · split_ifs with h
      · simpa only [h, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          lie_mem_span f (hword t) (lie_mem_span f (hword s) (hword t))
      · exact Submodule.zero_mem _

private theorem step (I : Ideal A) [I.IsTwoSided] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {x y u v cx cy z : A}
    (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) (hu : u ∈ I ^ m) (hv : v ∈ I ^ n)
    (hxu : x - u ∈ I ^ (m + 1)) (hyv : y - v ∈ I ^ (n + 1))
    (hxeq : m = 1 → x = u) (hyeq : n = 1 → y = v)
    (hcx : (2 : ℕ) • x - squareTerm m x - (2 : ℕ) • u - cx ∈ I ^ (m + 2))
    (hcy : (2 : ℕ) • y - squareTerm n y - (2 : ℕ) • v - cy ∈ I ^ (n + 2))
    (hz : z - ⁅x, y⁆ + ⁅x, y⁆ * x + ⁅x, y⁆ * y ∈ I ^ (m + n + 2)) :
    (2 : ℕ) • z - (2 : ℕ) • ⁅u, v⁆ -
      (⁅cx, v⁆ + ⁅u, cy⁆ + (if m = 1 then ⁅u, ⁅u, v⁆⁆ else 0) +
        (if n = 1 then ⁅v, ⁅u, v⁆⁆ else 0)) ∈ I ^ (m + n + 2) := by
  have hB := lie_mem_ideal_pow I hx hy
  have hdiff := lie_sub_lie_mem_ideal_pow I hx hy hu hv hxu hyv
  have hleft : (2 : ℕ) • (⁅x, y⁆ * x) - ⁅squareTerm m x, v⁆ +
      (if m = 1 then ⁅u, ⁅u, v⁆⁆ else 0) ∈ I ^ (m + n + 2) := by
    by_cases hm1 : m = 1
    · have he := hxeq hm1
      have h := mul_mem_ideal_pow I hdiff hx
      have h' : (⁅x, y⁆ - ⁅u, v⁆) * x ∈ I ^ (m + n + 2) := by
        simpa only [hm1, Nat.add_assoc] using h
      have hh := (I ^ (m + n + 2)).toAddSubgroup.nsmul_mem h' 2
      convert hh using 1
      simp only [squareTerm, if_pos hm1, he, two_nsmul, pow_two,
        LieRing.of_associative_ring_bracket]
      noncomm_ring
    · have h := mul_mem_ideal_pow I hB hx
      have h' := I.pow_le_pow_right (show m + n + 2 ≤ m + n + m by omega) h
      simpa only [squareTerm, if_neg hm1, zero_lie, sub_zero, add_zero] using
        (I ^ (m + n + 2)).toAddSubgroup.nsmul_mem h' 2
  have hright : (2 : ℕ) • (⁅x, y⁆ * y) - ⁅u, squareTerm n y⁆ +
      (if n = 1 then ⁅v, ⁅u, v⁆⁆ else 0) ∈ I ^ (m + n + 2) := by
    by_cases hn1 : n = 1
    · have he := hyeq hn1
      have h := mul_mem_ideal_pow I hdiff hy
      have h' : (⁅x, y⁆ - ⁅u, v⁆) * y ∈ I ^ (m + n + 2) := by
        simpa only [hn1, Nat.add_assoc] using h
      have hh := (I ^ (m + n + 2)).toAddSubgroup.nsmul_mem h' 2
      convert hh using 1
      simp only [squareTerm, if_pos hn1, he, two_nsmul, pow_two,
        LieRing.of_associative_ring_bracket]
      noncomm_ring
    · have h := mul_mem_ideal_pow I hB hy
      have h' := I.pow_le_pow_right (show m + n + 2 ≤ m + n + n by omega) h
      simpa only [squareTerm, if_neg hn1, lie_zero, sub_zero, add_zero] using
        (I ^ (m + n + 2)).toAddSubgroup.nsmul_mem h' 2
  have hl : ⁅(2 : ℕ) • x - squareTerm m x - (2 : ℕ) • u - cx, v⁆ ∈
      I ^ (m + n + 2) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using lie_mem_ideal_pow I hcx hv
  have hr : ⁅u, (2 : ℕ) • y - squareTerm n y - (2 : ℕ) • v - cy⁆ ∈
      I ^ (m + n + 2) := by
    simpa only [Nat.add_assoc] using lie_mem_ideal_pow I hu hcy
  have hcross : ⁅x - u, y - v⁆ ∈ I ^ (m + n + 2) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using lie_mem_ideal_pow I hxu hyv
  have h := (I ^ (m + n + 2)).sub_mem ((I ^ (m + n + 2)).sub_mem
    ((I ^ (m + n + 2)).add_mem ((I ^ (m + n + 2)).add_mem
      ((I ^ (m + n + 2)).add_mem ((I ^ (m + n + 2)).toAddSubgroup.nsmul_mem hz 2) hl) hr)
        ((I ^ (m + n + 2)).toAddSubgroup.nsmul_mem hcross 2)) hleft) hright
  convert h using 1
  simp only [two_nsmul, LieRing.of_associative_ring_bracket]
  noncomm_ring

/-- The doubled logarithm of a group word agrees through its next homogeneous degree. -/
theorem map_word_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (t : FreeMagma X) :
    (2 : ℕ) • (f (Words.eval g t) - 1) - squareTerm t.length (f (Words.eval g t) - 1) -
      (2 : ℕ) • Dynkin.eval (fun i => f (g i) - 1) t -
        correction (fun i => f (g i) - 1) t ∈ I ^ (t.length + 2) := by
  let v : X → A := fun i => f (g i) - 1
  have hdeg (s : FreeMagma X) : f (Words.eval g s) - 1 ∈ I ^ s.length := by
    simpa only [Words.weight_one] using Words.map_eval_sub_one_mem f I g (fun _ => 1)
      (fun x => by simpa only [Submodule.pow_one] using hf (g x)) s
  have heq (s : FreeMagma X) (hs : s.length = 1) : f (Words.eval g s) - 1 = Dynkin.eval v s := by
    cases s with
    | of i => rfl
    | mul a b => have ha := a.length_pos; have hb := b.length_pos; simp only [FreeMagma.length] at hs; omega
  have hlie (s : FreeMagma X) := lie_word_mem_ideal_pow I v (fun i => hf (g i)) s
  induction t using FreeMagma.rec with
  | of i =>
    simp only [Words.eval, Dynkin.eval, correction, FreeMagma.length, squareTerm, if_true]
    convert (I ^ (1 + 2)).zero_mem using 1
    abel
  | mul s t hs ht =>
    have h := step I s.length_pos t.length_pos (hdeg s) (hdeg t) (hlie s) (hlie t)
      (map_word_sub_one_sub_lie_mem f I hf g s) (map_word_sub_one_sub_lie_mem f I hf g t)
      (heq s) (heq t) hs ht (map_commutator_second_order_mem f I hf (hdeg s) (hdeg t))
    have hn : s.length + t.length ≠ 1 := by have hs := s.length_pos; have ht := t.length_pos; omega
    simpa only [Words.eval, Dynkin.eval, FreeMagma.length, squareTerm, if_neg hn, sub_zero,
      correction] using h

theorem lieCorrection_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (t : FreeMagma X)
    (hwords : ∀ s : FreeMagma X, s.length = t.length + 1 → Words.eval g s = 1) :
    lieCorrection (fun i => f (g i) - 1) t ∈ I ^ (t.length + 2) := by
  have hle : Submodule.span ℤ (Dynkin.eval (fun i => f (g i) - 1) ''
      {s : FreeMagma X | s.length = t.length + 1}) ≤ (I ^ (t.length + 2)).restrictScalars ℤ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change s.length = t.length + 1 at hs
    have h := map_word_sub_one_sub_lie_mem f I hf g s
    rw [hwords s hs, map_one, sub_self, zero_sub] at h
    change Dynkin.eval (fun i => f (g i) - 1) s ∈ I ^ (t.length + 2)
    simpa only [neg_neg, hs, Nat.add_assoc] using (I ^ (s.length + 1)).neg_mem h
  exact hle (lieCorrection_degree (fun i => f (g i) - 1) t)

/-- In the last nonzero group degree, the Lie correction vanishes one degree further. -/
theorem top_word_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (t : FreeMagma X) (ht : 2 ≤ t.length)
    (hwords : ∀ s : FreeMagma X, s.length = t.length + 1 → Words.eval g s = 1) :
    (2 : ℕ) • (f (Words.eval g t) - 1) - (2 : ℕ) • Dynkin.eval (fun i => f (g i) - 1) t +
      squareInsertion (fun i => f (g i) - 1) t ∈ I ^ (t.length + 2) := by
  have h := (I ^ (t.length + 2)).add_mem (map_word_mem f I hf g t)
    (lieCorrection_mem f I hf g t hwords)
  simp only [squareTerm, if_neg (show t.length ≠ 1 by omega), sub_zero, correction_eq] at h
  convert h using 1
  abel

theorem top_word_power_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (g : X → G) (t : FreeMagma X) (ht : 2 ≤ t.length)
    (hwords : ∀ s : FreeMagma X, s.length = t.length + 1 → Words.eval g s = 1) (k : ℕ) :
    f (Words.eval g t ^ (2 * k)) - 1 - k •
      ((2 : ℕ) • Dynkin.eval (fun i => f (g i) - 1) t -
        squareInsertion (fun i => f (g i) - 1) t) ∈ I ^ (t.length + 2) := by
  have hdeg : f (Words.eval g t) - 1 ∈ I ^ t.length := by
    simpa only [Words.weight_one] using Words.map_eval_sub_one_mem f I g (fun _ => 1)
      (fun x => by simpa only [Submodule.pow_one] using hf (g x)) t
  have hsq : (f (Words.eval g t) - 1) * (f (Words.eval g t) - 1) ∈ I ^ (t.length + 2) :=
    I.pow_le_pow_right (by omega) (mul_mem_ideal_pow I hdeg hdeg)
  have hpow := pow_sub_one_sub_nsmul_mem (I ^ (t.length + 2)) (f (Words.eval g t)) hsq (2 * k)
  have h := (I ^ (t.length + 2)).add_mem hpow
    ((I ^ (t.length + 2)).toAddSubgroup.nsmul_mem (top_word_mem f I hf g t ht hwords) k)
  rw [map_pow]
  convert h using 1
  simp only [smul_add, smul_sub, smul_smul, Nat.mul_comm k 2]
  abel

end DimTor.Grp.pTor.WordLogarithm
