import DimTor.Lie.nTor.PermutationWords
import DimTor.Lie.nTor.FirstLetter

/-! # The universal Dynkin coefficient identity -/

namespace DimTor.Lie.nTor.UniversalDynkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters PermutationWords
open scoped BigOperators

variable {R : Type*} [CommRing R] {n : ℕ}

theorem wordAction_map (σ : Equiv.Perm (Fin n)) (xs : List (Fin n))
    (z : Algebra R (Fin n)) :
    Dynkin.wordAction (R := R) generator (xs.map σ) z =
      Dynkin.wordAction (R := R) (generator ∘ σ) xs z := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, Dynkin.wordAction_cons, ih, Function.comp_apply]

theorem word_map (σ : Equiv.Perm (Fin n)) (xs : List (Fin n)) :
    Dynkin.word (R := R) (generator (R := R)) generator (xs.map σ) =
      Dynkin.word (R := R) (generator (R := R) ∘ σ) (generator ∘ σ) xs := by
  cases xs with
  | nil => rfl
  | cons i xs => exact wordAction_map σ xs (generator (σ i))

@[simp]
theorem rename_generator (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rename (R := R) σ (generator i) = generator (σ i) := by
  exact associativeEval_generators_single σ (FreeMonoid.of i) 1

theorem rename_dynkin_word (σ : Equiv.Perm (Fin n)) (xs : List (Fin n)) :
    rename σ (Dynkin.word (R := R) (generator (R := R)) generator xs) =
      Dynkin.word (R := R) (generator (R := R)) generator (xs.map σ) := by
  change (rename σ).toLieHom (Dynkin.word (R := R) generator generator xs) = _
  rw [Dynkin.word_natural]
  have hf : (rename (R := R) σ).toLieHom ∘ generator = generator ∘ σ := by
    funext i
    exact rename_generator σ i
  rw [hf]
  exact (word_map σ xs).symm

/-- The associative expansion of the left-normed bracket in the ordered alphabet. -/
def omega (n : ℕ) : Algebra R (Fin n) :=
  Dynkin.word (R := R) generator generator (word (1 : Equiv.Perm (Fin n))).toList

theorem omega_support (xs : FreeMonoid (Fin n)) (hx : xs ∈ (omega (R := R) n).support) :
    (xs.toList : Multiset (Fin n)) = Finset.univ.val := by
  have hword (ys : List (Fin n))
      (hy : xs ∈ (Dynkin.word (R := R) (generator (R := R)) generator ys).support) :
      (xs.toList : Multiset (Fin n)) = ys := by
    cases ys with
    | nil => simp [Dynkin.word] at hy
    | cons i ys =>
      simpa only [Dynkin.weight, Multiset.singleton_add] using
        multiset_wordAction (R := R) (FreeMagma.of i) ys xs hy
  exact (hword _ hx).trans (word_multiset 1)

/-- The ordered word occurs in its left-normed bracket with coefficient one. -/
theorem omega_coefficient (k : ℕ) :
    omega (R := R) (k + 1) (word 1) = 1 := by
  let xs : List (Fin (k + 1)) := (List.finRange k).map Fin.succ
  have hword : (word (1 : Equiv.Perm (Fin (k + 1)))).toList = 0 :: xs := by
    simp only [word, FreeMonoid.toList_ofList]
    change List.finRange (k + 1) = 0 :: xs
    exact List.finRange_succ
  have hzero : (0 : Fin (k + 1)) ∉ xs := by simp [xs]
  have hproj := FirstLetter.projection_wordAction (R := R) (0 : Fin (k + 1)) xs hzero
  have he := congrArg (fun P : Algebra R (Fin (k + 1)) => P (FreeMonoid.ofList xs)) hproj
  dsimp only at he
  rw [FirstLetter.projection_apply] at he
  have hmon : word (1 : Equiv.Perm (Fin (k + 1))) =
      FreeMonoid.of 0 * FreeMonoid.ofList xs :=
    FreeMonoid.toList.injective hword
  simpa only [omega, hword, Dynkin.word, hmon, MonoidAlgebra.single,
    Finsupp.single_eq_same] using he

theorem dynkin_single (σ : Equiv.Perm (Fin n)) (r : R) :
    Dynkin.map (R := R) generator generator (MonoidAlgebra.single (word σ) r) =
      r • rename σ (omega (R := R) n) := by
  rw [Dynkin.map_single, omega, rename_dynkin_word]
  congr 2
  have h := congrArg FreeMonoid.toList (map_word σ 1)
  simpa only [FreeMonoid.toList_map, mul_one] using h.symm

theorem dynkin_expansion (P : Algebra R (Fin n))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset (Fin n)) = Finset.univ.val) :
    Dynkin.map (R := R) generator generator P =
      ∑ σ : Equiv.Perm (Fin n), P (word σ) • rename σ (omega (R := R) n) := by
  calc
    _ = Dynkin.map (R := R) generator generator
        (∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (word σ) (P (word σ))) :=
      congrArg _ (PermutationWords.expansion P hP)
    _ = _ := by simp only [map_sum, dynkin_single]

/-- The cyclic trace calculation behind the universal coefficient defect.
It is integral and holds in every degree, without a primality hypothesis. -/
theorem row_character (t : FreeMagma (Fin n))
    (ht : Dynkin.weight (fun i : Fin n => ({i} : Multiset (Fin n))) t = Finset.univ.val) :
    (∑ σ : Equiv.Perm (Fin n), omega (R := R) n (word σ) *
        rename σ (Dynkin.expand (R := R) t) (word 1)) =
      n • Dynkin.expand (R := R) t (word 1) := by
  have hs (xs) (hx : xs ∈ (Dynkin.expand (R := R) t).support) :
      (xs.toList : Multiset (Fin n)) = Finset.univ.val :=
    (Dynkin.multiset_of_mem_expand_support t xs hx).trans ht
  have hlen : t.length = n := by
    have h := congrArg Multiset.card ht
    simpa using h
  simp only [rename_coefficient]
  rw [coefficient_pairing_comm]
  calc
    _ = (Dynkin.map (R := R) generator generator (Dynkin.expand (R := R) t)) (word 1) := by
      rw [dynkin_expansion _ hs]
      change _ = (Finsupp.lapply (word 1) : Algebra R (Fin n) →ₗ[R] R)
        (∑ σ : Equiv.Perm (Fin n),
          (Dynkin.expand (R := R) t (word σ)) • rename σ (omega (R := R) n))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [map_smul]
      change _ = Dynkin.expand (R := R) t (word σ) * rename σ (omega (R := R) n) (word 1)
      rw [rename_coefficient]
    _ = _ := by rw [Dynkin.dynkin, hlen]; rfl

end

end DimTor.Lie.nTor.UniversalDynkin
