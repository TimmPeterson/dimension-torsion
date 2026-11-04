import DimTor.Grp.pTor.QuadraticLog

/-! # Palindromic words and integral relation lifts -/

namespace DimTor.Grp.pTor.PalindromicWords

variable {G A : Type*} [Group G] [Ring A]

/-- Read a list forwards and then backwards, using each entry twice. -/
def word : List G → G
  | [] => 1
  | x :: xs => x * word xs * x

theorem map_word {H : Type*} [Group H] (f : G →* H) (xs : List G) :
    f (word xs) = word (xs.map f) := by
  induction xs with
  | nil => exact map_one f
  | cons x xs ih => simp only [word, map_mul, ih, List.map_cons]

theorem word_eq_prod_reverse (xs : List G) : word xs = xs.prod * xs.reverse.prod := by
  induction xs with
  | nil => simp [word]
  | cons x xs ih => simp [word, ih, List.prod_append, mul_assoc]

/-- The twice-logarithm of a palindromic word is twice the sum of the input logarithms. -/
theorem logTwice_word_sub_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (xs : List G) :
    logTwice (f (word xs)) - (2 : ℕ) • (xs.map (fun x => logTwice (f x))).sum ∈ I ^ 3 := by
  induction xs with
  | nil => simp [word]
  | cons x xs ih =>
    have h := logTwice_sandwich_sub_mem I (f x) (f (word xs)) (hf x) (hf (word xs))
    have hs := (I ^ 3).add_mem h ih
    have he : (logTwice (f x * f (word xs) * f x) - (2 : ℕ) • logTwice (f x) -
        logTwice (f (word xs))) +
          (logTwice (f (word xs)) - (2 : ℕ) • (xs.map (fun x => logTwice (f x))).sum) =
        logTwice (f (word (x :: xs))) -
          (2 : ℕ) • ((x :: xs).map (fun x => logTwice (f x))).sum := by
      simp only [word, map_mul, List.map_cons, List.sum_cons, smul_add]
      abel
    rwa [he] at hs

theorem power_logTwice_sum_mem (f : G →* A) (I : Ideal A) [I.IsTwoSided]
    (hf : ∀ g, f g - 1 ∈ I) (xs : List G) (k : ℕ)
    (hpow : f (word xs) ^ (2 * k) - 1 ∈ I ^ 3) :
    (2 * k) • (xs.map (fun x => logTwice (f x))).sum ∈ I ^ 3 := by
  have h := (I ^ 3).sub_mem (half_even_power_logTwice_mem I _ (hf _) k hpow)
    ((I ^ 3).toAddSubgroup.nsmul_mem (logTwice_word_sub_mem f I hf xs) k)
  simpa only [smul_sub, sub_sub_cancel, smul_smul, Nat.mul_comm k 2] using h

end DimTor.Grp.pTor.PalindromicWords
