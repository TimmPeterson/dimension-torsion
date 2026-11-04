import DimTor.Grp.pTor.ScalarCongruence
import DimTor.Grp.pTor.PowerLinearization

/-! # Detecting weighted commutators by their leading Lie terms -/

namespace DimTor.Grp.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor
open scoped commutatorElement

variable {A G X : Type*} [Ring A] [Group G]

theorem weight_cost_bound (w a : X → ℕ) (h : ∀ i, 2 * w i ≤ 2 + a i) (t : FreeMagma X) :
    2 * Dynkin.weight w t ≤ 2 * t.length + Dynkin.weight a t := by
  induction t using FreeMagma.rec with
  | of i => exact h i
  | mul s t hs ht => simp only [Dynkin.weight, FreeMagma.length]; omega

theorem eval_scaled_inputs (m : ℤ) (a : X → ℕ) (u : X → A) (t : FreeMagma X) :
    Dynkin.eval (fun i => m ^ a i • u i) t = m ^ Dynkin.weight a t • Dynkin.eval u t := by
  induction t using FreeMagma.rec with
  | of i => rfl
  | mul s t hs ht =>
    simp only [Dynkin.eval, hs, ht, smul_lie, lie_smul, smul_smul, Dynkin.weight, pow_add]
    rw [mul_comm]

theorem balanced_lie_approximation (I : Ideal A) [I.IsTwoSided]
    (w a : X → ℕ) (hcost : ∀ i, 2 * w i ≤ 2 + a i) (u v : X → A)
    (hu : ∀ i, u i ∈ I) (hv : ∀ i, v i ∈ I)
    (he : ∀ i, 2 * w i = 2 + a i → u i - v i ∈ I ^ 2)
    (t : FreeMagma X) (ht : 2 * Dynkin.weight w t = 2 * t.length + Dynkin.weight a t) :
    Dynkin.eval u t - Dynkin.eval v t ∈ I ^ (t.length + 1) := by
  induction t using FreeMagma.rec with
  | of i => exact he i ht
  | mul s t hs ht' =>
    have hbs := weight_cost_bound w a hcost s
    have hbt := weight_cost_bound w a hcost t
    simp only [Dynkin.weight, FreeMagma.length] at ht
    exact lie_sub_lie_mem_ideal_pow I
      (lie_word_mem_ideal_pow I u hu s) (lie_word_mem_ideal_pow I u hu t)
      (lie_word_mem_ideal_pow I v hv s) (lie_word_mem_ideal_pow I v hv t)
      (hs (by omega)) (ht' (by omega))

theorem balanced_top_word (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    {p : ℕ} (hI : I ^ (p + 1) = ⊥) (hf : ∀ g, f g - 1 ∈ I)
    (m : ℤ) (g : X → G) (w a : X → ℕ) (hcost : ∀ i, 2 * w i ≤ 2 + a i)
    (u : X → A) (hu : ∀ i, u i ∈ I)
    (he : ∀ i, 2 * w i = 2 + a i → f (g i) - 1 - m ^ a i • u i ∈ I ^ 2)
    (t : FreeMagma X) (ht : t.length = p)
    (hb : 2 * Dynkin.weight w t = 2 * t.length + Dynkin.weight a t) :
    f (Words.eval g t) - 1 = m ^ Dynkin.weight a t • Dynkin.eval u t := by
  have h1 := map_word_sub_one_sub_lie_mem f I hf g t
  have h2 := balanced_lie_approximation I w a hcost (fun i => f (g i) - 1)
    (fun i => m ^ a i • u i) (fun i => hf (g i))
    (fun i => I.toAddSubgroup.zsmul_mem (hu i) _) he t hb
  have h := (I ^ (t.length + 1)).add_mem h1 h2
  rw [sub_add_sub_cancel, ht, hI, Submodule.mem_bot, eval_scaled_inputs] at h
  exact sub_eq_zero.mp h

theorem character_dvd_of_scalarIdeal (χ : A →ₗ[ℤ] ℤ) {m : ℤ} {x : A}
    (hx : x ∈ scalarIdeal m) : m ∣ χ x := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨χ u, by rw [map_smul, smul_eq_mul]⟩

theorem mul_mem_scalarIdeal_of_top_error (I : Ideal A) [I.IsTwoSided]
    {p : ℕ} (hI : I ^ (p + 1) = ⊥) {m : ℤ} {x y : A}
    (hx : x ∈ scalarIdeal m ⊔ I ^ p) (hy : y ∈ I) : x * y ∈ scalarIdeal m := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have h := mul_mem_ideal_pow I hv (show y ∈ I ^ 1 by simpa only [Submodule.pow_one] using hy)
  rw [hI, Submodule.mem_bot] at h
  rw [add_mul, h, add_zero]
  exact (scalarIdeal m).mul_mem_right _ hu

def detectingSubgroup (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (p : ℕ) (hI : I ^ (p + 1) = ⊥) (hf : ∀ g, f g - 1 ∈ I)
    (m : ℤ) (χ : A →ₗ[ℤ] ℤ) : Subgroup G where
  carrier := {g | g ∈ scalarCongruence f (I ^ p) m ∧ m ∣ χ (f g - 1)}
  one_mem' := by
    change 1 ∈ scalarCongruence f (I ^ p) m ∧ m ∣ χ (f 1 - 1)
    simp only [map_one, sub_self, map_zero, dvd_zero, and_true]
    exact Subgroup.one_mem _
  mul_mem' := by
    rintro g h ⟨hg, hχg⟩ ⟨hh, hχh⟩
    refine ⟨(scalarCongruence f (I ^ p) m).mul_mem hg hh, ?_⟩
    have hd := character_dvd_of_scalarIdeal χ (mul_mem_scalarIdeal_of_top_error I hI
      ((mem_scalarCongruence_iff _ _ _ _).mp hg) (hf h))
    have he : f (g * h) - 1 = (f g - 1) + (f h - 1) + (f g - 1) * (f h - 1) := by
      rw [map_mul]; noncomm_ring
    rw [he, map_add, map_add]
    exact dvd_add (dvd_add hχg hχh) hd
  inv_mem' := by
    rintro g ⟨hg, hχg⟩
    refine ⟨(scalarCongruence f (I ^ p) m).inv_mem hg, ?_⟩
    have hd := character_dvd_of_scalarIdeal χ (mul_mem_scalarIdeal_of_top_error I hI
      ((mem_scalarCongruence_iff _ _ _ _).mp hg) (hf g⁻¹))
    have hi : f g * f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have he : f g⁻¹ - 1 = -(f g - 1) - (f g - 1) * (f g⁻¹ - 1) := by
      calc
        _ = f g⁻¹ - f g * f g⁻¹ := by rw [hi]
        _ = _ := by noncomm_ring
    rw [he, map_sub, map_neg]
    exact dvd_sub (dvd_neg.mpr hχg) hd

theorem weighted_word_detected (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    {p : ℕ} (hp : 2 ≤ p) (hI : I ^ (p + 1) = ⊥) (hf : ∀ g, f g - 1 ∈ I)
    (m : ℤ) (χ : A →ₗ[ℤ] ℤ) (g : X → G) (w a : X → ℕ)
    (hw : ∀ i, w i ≤ 3) (hcost : ∀ i, 2 * w i ≤ 2 + a i)
    (hg : ∀ i, g i ∈ scalarCongruence f (I ^ p) (m ^ a i))
    (u : X → A) (hu : ∀ i, u i ∈ I)
    (he : ∀ i, 2 * w i = 2 + a i → f (g i) - 1 - m ^ a i • u i ∈ I ^ 2)
    (hχ : ∀ t : FreeMagma X, t.length = p → p + 2 ≤ Dynkin.weight w t →
      m ∣ χ (Dynkin.eval u t))
    (t : FreeMagma X) (ht : p + 2 ≤ Dynkin.weight w t) :
    Words.eval g t ∈ detectingSubgroup f I p hI hf (m ^ 5) χ := by
  have hlen : 2 ≤ t.length := by
    cases t using FreeMagma.rec with
    | of i => have h := hw i; change p + 2 ≤ w i at ht; simp only [FreeMagma.length]; omega
    | mul s t => have hs := s.length_pos; have ht := t.length_pos; change 2 ≤ s.length + t.length; omega
  by_cases hhigh : 5 ≤ Dynkin.weight a t
  · have hd := scalarIdeal_mono (pow_dvd_pow m hhigh)
      (word_mem_scalarIdeal f I (by omega) hI hf m g a hg t hlen)
    exact ⟨(mem_scalarCongruence_iff _ _ _ _).mpr
      ((show scalarIdeal (m ^ 5) ≤ scalarIdeal (m ^ 5) ⊔ I ^ p from le_sup_left) hd),
      character_dvd_of_scalarIdeal χ hd⟩
  · have hbound := weight_cost_bound w a hcost t
    have hdeg := Words.map_eval_sub_one_mem f I g (fun _ => 1)
      (fun i => by simpa only [Submodule.pow_one] using hf (g i)) t
    rw [Words.weight_one] at hdeg
    have hplen : p ≤ t.length := by omega
    have htop : f (Words.eval g t) - 1 ∈ I ^ p := Ideal.pow_le_pow_right hplen hdeg
    refine ⟨(mem_scalarCongruence_iff _ _ _ _).mpr
      ((show I ^ p ≤ scalarIdeal (m ^ 5) ⊔ I ^ p from le_sup_right) htop), ?_⟩
    by_cases heq : t.length = p
    · have ha : Dynkin.weight a t = 4 := by omega
      have hb : 2 * Dynkin.weight w t = 2 * t.length + Dynkin.weight a t := by omega
      rw [balanced_top_word f I hI hf m g w a hcost u hu he t heq hb, map_smul, smul_eq_mul, ha]
      obtain ⟨k, hk⟩ := hχ t heq ht
      exact ⟨k, by rw [hk]; ring⟩
    · have hzero := Ideal.pow_le_pow_right (show p + 1 ≤ t.length by omega) hdeg
      rw [hI, Submodule.mem_bot] at hzero
      rw [hzero, map_zero]
      exact dvd_zero _

end

end DimTor.Grp.pTor
