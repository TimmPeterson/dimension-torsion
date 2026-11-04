import DimTor.Grp.pTor.BinomialDivisibility
import DimTor.Grp.pTor.LeadingTerm

/-! # Scalar divisibility modulo the top degree

Top-degree errors disappear inside a commutator. Consequently the scalar
divisibility of its inputs multiplies without a loss of precision.
-/

namespace DimTor.Grp.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor
open scoped commutatorElement

variable {A G X : Type*} [Ring A] [Group G]

def scalarIdeal (m : ℤ) : Ideal A where
  carrier := {x | ∃ y, m • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, smul_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨a * x, (mul_smul_comm _ _ _).symm⟩

instance scalarIdeal_isTwoSided (m : ℤ) : (scalarIdeal (A := A) m).IsTwoSided where
  mul_mem_of_left a h := by
    obtain ⟨x, rfl⟩ := h
    exact ⟨x * a, (smul_mul_assoc _ _ _).symm⟩

instance scalarIdeal_sup_isTwoSided (m : ℤ) (I : Ideal A) [I.IsTwoSided] :
    (scalarIdeal m ⊔ I).IsTwoSided where
  mul_mem_of_left a h := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨u * a, (scalarIdeal m).mul_mem_right _ hu,
      v * a, I.mul_mem_right _ hv, rfl⟩

theorem scalarIdeal_mul {m n : ℤ} {x y : A}
    (hx : x ∈ scalarIdeal m) (hy : y ∈ scalarIdeal n) : x * y ∈ scalarIdeal (m * n) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u * v, by rw [smul_mul_assoc, mul_smul_comm, smul_smul]⟩

theorem scalarIdeal_mono {m n : ℤ} (h : m ∣ n) : scalarIdeal (A := A) n ≤ scalarIdeal m := by
  obtain ⟨k, rfl⟩ := h
  rintro _ ⟨x, rfl⟩
  exact ⟨k • x, smul_smul _ _ _⟩

def scalarCongruence (f : G →* A) (I : Ideal A) [I.IsTwoSided] (m : ℤ) : Subgroup G :=
  ((Ideal.Quotient.mk (scalarIdeal m ⊔ I)).toMonoidHom.comp f).ker

theorem mem_scalarCongruence_iff (f : G →* A) (I : Ideal A) [I.IsTwoSided] (m : ℤ) (g : G) :
    g ∈ scalarCongruence f I m ↔ f g - 1 ∈ scalarIdeal m ⊔ I := by
  change Ideal.Quotient.mk (scalarIdeal m ⊔ I) (f g) = 1 ↔ _
  exact Ideal.Quotient.mk_eq_one_iff_sub_mem _

instance scalarCongruence_normal (f : G →* A) (I : Ideal A) [I.IsTwoSided] (m : ℤ) :
    (scalarCongruence f I m).Normal := MonoidHom.normal_ker _

theorem scalarIdeal_pow_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    {p a k : ℕ} (hp : p.Prime) (hk : p ^ a ∣ k) (g : G) (hg : f g - 1 ∈ I) :
    g ^ k ∈ scalarCongruence f (I ^ p) (p ^ a) := by
  let J := scalarIdeal (A := A) (p ^ a : ℤ) ⊔ I ^ p
  let q := Ideal.Quotient.mk J
  have hz : (p ^ a : ℕ) • (1 : A ⧸ J) = 0 := by
    rw [← map_one q, ← map_nsmul q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show scalarIdeal (p ^ a : ℤ) ≤ J from le_sup_left)
    exact ⟨1, by simp only [← Nat.cast_pow, natCast_zsmul]⟩
  have hd : (q (f g - 1)) ^ p = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show I ^ p ≤ J from le_sup_right) (Ideal.pow_mem_pow hg p)
  have he := one_add_pow_eq_one_of_prime_pow hp hk hz (q (f g - 1)) hd
  change q (f (g ^ k)) = 1
  rw [map_pow, map_pow]
  have hc : 1 + q (f g - 1) = q (f g) := by rw [map_sub, map_one]; abel
  rwa [hc] at he

theorem mul_mem_scalarIdeal_of_top_errors (I : Ideal A) [I.IsTwoSided] {p : ℕ}
    (hp : 0 < p) (hI : I ^ (p + 1) = ⊥) {m n : ℤ} {x y : A}
    (hx : x ∈ I) (hy : y ∈ I)
    (hm : x ∈ scalarIdeal m ⊔ I ^ p) (hn : y ∈ scalarIdeal n ⊔ I ^ p) :
    x * y ∈ scalarIdeal (m * n) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hn
  have huI : u ∈ I := by simpa only [add_sub_cancel_right] using I.sub_mem hx (Ideal.pow_le_self hp.ne' hv)
  have hsI : s ∈ I := by simpa only [add_sub_cancel_right] using I.sub_mem hy (Ideal.pow_le_self hp.ne' ht)
  have hleft {a b : A} (ha : a ∈ I) (hb : b ∈ I ^ p) : a * b = 0 := by
    have h := mul_mem_ideal_pow I (show a ∈ I ^ 1 by simpa only [Submodule.pow_one] using ha) hb
    rw [Nat.add_comm 1, hI] at h
    exact h
  have hright {a b : A} (ha : a ∈ I ^ p) (hb : b ∈ I) : a * b = 0 := by
    have h := mul_mem_ideal_pow I ha (show b ∈ I ^ 1 by simpa only [Submodule.pow_one] using hb)
    rw [hI] at h
    exact h
  have he : (u + v) * (s + t) = u * s := by
    rw [add_mul, mul_add, hleft huI ht, hright hv hy, add_zero, add_zero]
  rw [he]
  exact scalarIdeal_mul hu hs

theorem commutator_mem_scalarIdeal_of_top_errors (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    {p : ℕ} (hp : 0 < p) (hI : I ^ (p + 1) = ⊥) (hf : ∀ g, f g - 1 ∈ I)
    {m n : ℤ} {x y : G} (hx : x ∈ scalarCongruence f (I ^ p) m)
    (hy : y ∈ scalarCongruence f (I ^ p) n) : f ⁅x, y⁆ - 1 ∈ scalarIdeal (m * n) := by
  rw [mem_scalarCongruence_iff] at hx hy
  have hxy := mul_mem_scalarIdeal_of_top_errors I hp hI (hf x) (hf y) hx hy
  have hyx := mul_mem_scalarIdeal_of_top_errors I hp hI (hf y) (hf x) hy hx
  rw [mul_comm n m] at hyx
  rw [map_commutator_sub_one]
  exact (scalarIdeal (m * n)).mul_mem_right _
    ((scalarIdeal (m * n)).mul_mem_right _ ((scalarIdeal (m * n)).sub_mem hxy hyx))

theorem word_mem_scalarCongruence (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    {p : ℕ} (hp : 0 < p) (hI : I ^ (p + 1) = ⊥) (hf : ∀ g, f g - 1 ∈ I)
    (m : ℤ) (g : X → G) (a : X → ℕ)
    (hg : ∀ x, g x ∈ scalarCongruence f (I ^ p) (m ^ a x)) (t : FreeMagma X) :
    Words.eval g t ∈ scalarCongruence f (I ^ p) (m ^ Dynkin.weight a t) := by
  induction t using FreeMagma.rec with
  | of x => exact hg x
  | mul s t hs ht =>
    rw [mem_scalarCongruence_iff]
    apply (show scalarIdeal _ ≤ scalarIdeal _ ⊔ I ^ p from le_sup_left)
    simpa only [Dynkin.weight, pow_add] using
      commutator_mem_scalarIdeal_of_top_errors f I hp hI hf hs ht

theorem word_mem_scalarIdeal (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    {p : ℕ} (hp : 0 < p) (hI : I ^ (p + 1) = ⊥) (hf : ∀ g, f g - 1 ∈ I)
    (m : ℤ) (g : X → G) (a : X → ℕ)
    (hg : ∀ x, g x ∈ scalarCongruence f (I ^ p) (m ^ a x))
    (t : FreeMagma X) (ht : 2 ≤ t.length) :
    f (Words.eval g t) - 1 ∈ scalarIdeal (m ^ Dynkin.weight a t) := by
  cases t using FreeMagma.rec with
  | of x => simp only [FreeMagma.length] at ht; omega
  | mul s t =>
    simpa only [Dynkin.weight, pow_add] using commutator_mem_scalarIdeal_of_top_errors f I hp hI hf
      (word_mem_scalarCongruence f I hp hI hf m g a hg s)
      (word_mem_scalarCongruence f I hp hI hf m g a hg t)

end

end DimTor.Grp.pTor
