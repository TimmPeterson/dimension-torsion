import DimTor.Grp.pTor.SeedCharacter
import Mathlib.GroupTheory.OrderOfElement

/-! # An integral lift of the detecting character

The lift is linear on words. Reducing it modulo the original detector modulus
recovers that detector, so multiplying by the fourth-power scale preserves the
prime-order obstruction in a correspondingly larger modulus.
-/

namespace DimTor.Grp.pTor.SeedPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters

def modulus (n : ℕ) : ℕ := (n + 2) ^ (4 * Seed.RankThree.width n + 2)

theorem modulus_pos (n : ℕ) : 0 < modulus n := Nat.pow_pos (by omega)

def scaleParameter (n : ℕ) : ℕ :=
  if n = 0 then 2 ^ (4 * Seed.RankThree.width n + 1) else modulus n

def scaleUnit (n : ℕ) : ℕ := if n = 0 then 1 else 2

theorem scale_eq (n : ℕ) : 2 * scaleParameter n = scaleUnit n * modulus n := by
  by_cases hn : n = 0
  · subst n
    change 2 * 2 ^ (4 * Seed.RankThree.width 0 + 1) =
      1 * 2 ^ (4 * Seed.RankThree.width 0 + 2)
    rw [one_mul]
    calc
      _ = 2 ^ (4 * Seed.RankThree.width 0 + 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((4 * Seed.RankThree.width 0 + 1) + 1) := (pow_succ _ _).symm
      _ = _ := rfl
  · simp only [scaleParameter, scaleUnit, if_neg hn]

theorem modulus_coprime_scaleUnit (n : ℕ) (hp : (n + 2).Prime) :
    (modulus n).Coprime (scaleUnit n ^ 4) := by
  apply Nat.Coprime.pow_right 4
  apply Nat.Coprime.pow_left
  by_cases hn : n = 0
  · simp only [scaleUnit, if_pos hn]
    exact Nat.coprime_one_right _
  · rw [scaleUnit, if_neg hn]
    apply hp.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

def integerCharacter (n : ℕ) : Algebra ℤ (Input n) →ₗ[ℤ] ℤ :=
  linear (fun xs => ((tensorCharacter n
    (MonoidAlgebra.single (FreeMonoid.ofList xs) 1)).val : ℤ))

theorem integerCharacter_cast (n : ℕ) (P : Algebra ℤ (Input n)) :
    (integerCharacter n P : Detector.Value n) = tensorCharacter n P := by
  letI : NeZero (modulus n) := ⟨(modulus_pos n).ne'⟩
  haveI : NeZero ((n + 2) ^ (4 * Seed.RankThree.width n + 2)) := ‹NeZero (modulus n)›
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, Int.cast_add, hP, hQ]
  | single xs r =>
    have hs : (Finsupp.single xs r : Algebra ℤ (Input n)) =
        r • MonoidAlgebra.single xs 1 := by
      change Finsupp.single xs r = r • Finsupp.single xs (1 : ℤ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change ((linear (M := ℤ) _ (MonoidAlgebra.single xs r) : ℤ) : Detector.Value n) = _
    rw [linear_single, hs, map_smul]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_id, FreeMonoid.ofList_toList,
      ZMod.natCast_zmod_val]

theorem integerCharacter_dvd_of_evaluation_eq_zero (n : ℕ)
    {z : FreeLieAlgebra ℤ (Input n)} (hz : evaluation n z = 0) :
    (modulus n : ℤ) ∣ integerCharacter n (expansion z) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (integerCharacter n (expansion z) : Detector.Value n) = 0
  rw [integerCharacter_cast, tensorCharacter_eq_zero_of_evaluation_eq_zero n hz]

theorem evaluation_word_eq_zero_of_weight {X : Type*} (n : ℕ) (f : X → Input n) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries ℤ (Input n) (Input n) (w i))
    (t : FreeMagma X) (ht : n + 4 ≤ Dynkin.weight (fun i => w i + 1) t) :
    evaluation n (Dynkin.eval (FreeLieAlgebra.of ℤ ∘ f) t) = 0 := by
  have h := Dynkin.eval_mem_lowerCentralSeries (R := ℤ) f w hf t
  have h' := LieModule.antitone_lowerCentralSeries ℤ (Input n) (Input n)
    (show n + 3 ≤ Dynkin.weight (fun i => w i + 1) t - 1 by omega) h
  rw [Witness.lowerCentralSeries_eq_bot] at h'
  rw [Dynkin.eval_natural]
  have he : evaluation n ∘ (FreeLieAlgebra.of ℤ ∘ f) = f := by
    funext i
    simp [evaluation]
  rw [he]
  exact h'

theorem integerCharacter_word_dvd_of_weight {X : Type*} (n : ℕ) (f : X → Input n) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries ℤ (Input n) (Input n) (w i))
    (t : FreeMagma X) (ht : n + 4 ≤ Dynkin.weight (fun i => w i + 1) t) :
    (modulus n : ℤ) ∣ integerCharacter n (expansion (Dynkin.eval (FreeLieAlgebra.of ℤ ∘ f) t)) :=
  integerCharacter_dvd_of_evaluation_eq_zero n (evaluation_word_eq_zero_of_weight n f w hf t ht)

theorem tensorCharacter_polynomial_order (n : ℕ) (hp : (n + 2).Prime) :
    addOrderOf (tensorCharacter n (expansion (polynomial n hp))) = n + 2 := by
  letI : Fact (n + 2).Prime := ⟨hp⟩
  apply addOrderOf_eq_prime
  · rw [tensorCharacter_expansion, evaluation_polynomial, ← map_nsmul]
    rw [(Witness.element_dimension_and_multiple n hp).2, map_zero]
  · exact tensorCharacter_polynomial_ne_zero n hp

theorem integerCharacter_polynomial_dvd_iff (n : ℕ) (hp : (n + 2).Prime) (k : ℤ) :
    (modulus n : ℤ) ∣ k * integerCharacter n (expansion (polynomial n hp)) ↔ (n + 2 : ℤ) ∣ k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((k * integerCharacter n (expansion (polynomial n hp)) : ℤ) : Detector.Value n) = 0 ↔ _
  rw [Int.cast_mul, integerCharacter_cast, ← zsmul_eq_mul,
    ← addOrderOf_dvd_iff_zsmul_eq_zero, tensorCharacter_polynomial_order]
  norm_cast

theorem integerCharacter_scaled_dvd_iff (n : ℕ) (hp : (n + 2).Prime) (k : ℤ) :
    (((modulus n) ^ 5 : ℕ) : ℤ) ∣ k * (((2 * scaleParameter n) ^ 4 : ℕ) : ℤ) *
      integerCharacter n (expansion (polynomial n hp)) ↔ (n + 2 : ℤ) ∣ k := by
  let m : ℤ := modulus n
  let u : ℤ := scaleUnit n
  let z := integerCharacter n (expansion (polynomial n hp))
  have hm : m ≠ 0 := by dsimp only [m]; exact_mod_cast (modulus_pos n).ne'
  have hc : IsCoprime m (u ^ 4) := by
    simpa only [m, u, Nat.cast_pow] using (modulus_coprime_scaleUnit n hp).isCoprime
  have he : (((2 * scaleParameter n) ^ 4 : ℕ) : ℤ) = m ^ 4 * u ^ 4 := by
    rw [scale_eq]
    simp only [Nat.cast_pow, Nat.cast_mul]
    change (u * m) ^ 4 = m ^ 4 * u ^ 4
    ring
  change ((modulus n ^ 5 : ℕ) : ℤ) ∣ k * _ * z ↔ _
  rw [Nat.cast_pow, he]
  change m ^ 5 ∣ k * (m ^ 4 * u ^ 4) * z ↔ _
  rw [show m ^ 5 = m ^ 4 * m by ring,
    show k * (m ^ 4 * u ^ 4) * z = m ^ 4 * (u ^ 4 * (k * z)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 4 hm)]
  have hcancel : m ∣ u ^ 4 * (k * z) ↔ m ∣ k * z :=
    ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [hcancel]
  exact integerCharacter_polynomial_dvd_iff n hp k

def integerQuotientCharacter (n : ℕ) : TruncatedAlgebra.Ring ℤ (Input n) (n + 2) →ₗ[ℤ] ℤ :=
  TruncatedAlgebra.degreeCharacter (n + 2) (integerCharacter n)

theorem integerQuotientCharacter_polynomial (n : ℕ) (hp : (n + 2).Prime) :
    integerQuotientCharacter n (TruncatedAlgebra.quotientMap ℤ (Input n) (n + 2)
      (expansion (polynomial n hp))) = integerCharacter n (expansion (polynomial n hp)) :=
  TruncatedAlgebra.degreeCharacter_expansion _ _ (polynomial_degree n hp)

end

end DimTor.Grp.pTor.SeedPolynomial
