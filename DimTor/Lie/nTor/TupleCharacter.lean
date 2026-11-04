import DimTor.Lie.nTor.TupleRelation
import DimTor.Lie.nTor.WordLength

/-! # A coefficient character for the tuple relation -/

namespace DimTor.Lie.nTor.TupleRelation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters PermutationWords UniversalDynkin
open scoped BigOperators

variable {R : Type*} [CommRing R] {k : ℕ}

def oldProjection : Algebra R (Alphabet k) →ₐ[R] Algebra R (Fin (k + 1)) :=
  associativeEval (Sum.elim generator (fun _ => 0))

/-- Identify the tail with one permutation, and optionally retain its private letter. -/
def collapse (σ : Equiv.Perm (Fin (k + 1))) (keep : Bool) :
    Algebra R (Alphabet k) →ₐ[R] Algebra R (Fin (k + 1)) :=
  associativeEval (Sum.elim generator (Sum.elim (generator ∘ σ)
    (fun τ => if keep = true ∧ τ = σ then generator (σ (Fin.last k)) else 0)))

@[simp] theorem oldProjection_old (i : Fin (k + 1)) :
    oldProjection (old (R := R) i) = generator i := by
  simp [oldProjection, old, generator]

@[simp] theorem oldProjection_tail (i : Fin (k + 1)) :
    oldProjection (tail (R := R) i) = 0 := by
  simp [oldProjection, tail, generator]

@[simp] theorem oldProjection_private (σ : Equiv.Perm (Fin (k + 1))) :
    oldProjection (privateLetter (R := R) σ) = 0 := by
  simp [oldProjection, privateLetter, generator]

@[simp] theorem collapse_old (σ : Equiv.Perm (Fin (k + 1))) (b : Bool)
    (i : Fin (k + 1)) :
    collapse σ b (old (R := R) i) = generator i := by
  simp [collapse, old, generator]

@[simp] theorem collapse_tail (σ : Equiv.Perm (Fin (k + 1))) (b : Bool)
    (i : Fin (k + 1)) :
    collapse σ b (tail (R := R) i) = generator (σ i) := by
  simp [collapse, tail, generator, Function.comp_def]

@[simp] theorem collapse_private (σ τ : Equiv.Perm (Fin (k + 1))) (b : Bool) :
    collapse σ b (privateLetter (R := R) τ) =
      if b = true ∧ τ = σ then generator (σ (Fin.last k)) else 0 := by
  simp [collapse, privateLetter, generator]

/-- Subtracting the map that erases the private letter selects its contribution. -/
def character : Algebra R (Alphabet k) →ₗ[R] R :=
  (Finsupp.lapply (word 1)).comp oldProjection.toLinearMap +
    ∑ σ : Equiv.Perm (Fin (k + 1)),
      (Finsupp.lapply (word 1)).comp
        ((collapse σ true).toLinearMap - (collapse σ false).toLinearMap)

theorem character_apply (P : Algebra R (Alphabet k)) :
    character P = oldProjection P (word 1) +
      ∑ σ : Equiv.Perm (Fin (k + 1)),
        (collapse σ true P (word 1) - collapse σ false P (word 1)) := by
  change oldProjection P (word 1) +
    (∑ σ : Equiv.Perm (Fin (k + 1)),
      (Finsupp.lapply (word 1)).comp
        ((collapse σ true).toLinearMap - (collapse σ false).toLinearMap)) P = _
  rw [LinearMap.sum_apply]
  rfl

theorem associativeEval_generators {X : Type*} (P : Algebra R X) :
    associativeEval generator P = P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih']
  | single xs r =>
    simpa only [FreeMonoid.map_id] using
      associativeEval_generators_single (R := R) id xs r

theorem character_old (P : Algebra R (Fin (k + 1))) :
    character (associativeEval old P) = P (word 1) := by
  rw [character_apply]
  have hp : oldProjection (associativeEval (old (R := R)) P) = P := by
    rw [associativeEval_natural]
    simpa only [Function.comp_def, oldProjection_old] using associativeEval_generators P
  have hc (σ : Equiv.Perm (Fin (k + 1))) (b : Bool) :
      collapse σ b (associativeEval (old (R := R)) P) = P := by
    rw [associativeEval_natural]
    simpa only [Function.comp_def, collapse_old] using associativeEval_generators P
  simp only [hp, hc, sub_self, Finset.sum_const_zero, add_zero]

theorem character_endpoint (P : Algebra R (Fin (k + 1)))
    (σ : Equiv.Perm (Fin (k + 1))) :
    character (associativeEval (endpoint σ) P) = rename σ P (word 1) := by
  have h : associativeEval (endpoint (R := R) σ) P = associativeEval old (rename σ P) := by
    exact (associativeEval_substitute_generators old σ P).symm
  rw [h, character_old]

theorem collapse_frame (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ) :
    collapse (R := R) σ true ∘ TuplePaths.frame (initial σ) (endpoint σ) r =
      generator ∘ σ := by
  funext i
  simp only [Function.comp_apply, TuplePaths.frame]
  split_ifs with hi
  · simp [endpoint]
  · by_cases h : i = Fin.last k
    · subst i
      simp [initial]
    · simp [initial, Function.update_of_ne h]

/-- The character is constant along every replacement path, including intermediate frames. -/
theorem character_frame (P : Algebra R (Fin (k + 1)))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset (Fin (k + 1))) = Finset.univ.val)
    (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ) (hr : r ≤ k + 1) :
    character (associativeEval (TuplePaths.frame (initial σ) (endpoint σ) r) P) =
      rename σ P (word 1) := by
  classical
  by_cases hlast : r = k + 1
  · rw [hlast, TuplePaths.frame_card]
    exact character_endpoint P σ
  have hrk : r ≤ k := by omega
  let f := TuplePaths.frame (initial (R := R) σ) (endpoint σ) r
  have hlastval : f (Fin.last k) = privateLetter σ := by
    simp [f, TuplePaths.frame, initial, not_lt_of_ge hrk]
  have hz (H : Algebra R (Alphabet k) →ₐ[R] Algebra R (Fin (k + 1)))
      (hH : H (privateLetter σ) = 0) : H (associativeEval f P) = 0 := by
    rw [associativeEval_natural]
    exact (multilinearEval P hP).map_coord_zero (Fin.last k) (by
      simpa only [Function.comp_apply, hlastval] using hH)
  rw [character_apply, hz oldProjection (oldProjection_private σ),
    Finsupp.zero_apply, zero_add]
  rw [Finset.sum_eq_single σ]
  · have ht : collapse σ true (associativeEval f P) = rename σ P := by
      rw [associativeEval_natural]
      change associativeEval (collapse σ true ∘
        TuplePaths.frame (initial σ) (endpoint σ) r) P = _
      rw [collapse_frame]
      rfl
    rw [ht, hz (collapse σ false) (by simp), Finsupp.zero_apply, sub_zero]
  · intro τ _ hτσ
    rw [hz (collapse τ true) (by simp [Ne.symm hτσ]),
      hz (collapse τ false) (by simp)]
    simp
  · simp

theorem character_link (P : Algebra R (Fin (k + 1)))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset (Fin (k + 1))) = Finset.univ.val)
    (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    character (R := R) (associativeEval (tuple (some (σ, i))) P) = 0 := by
  have h := TuplePaths.map_link (multilinearEval P hP)
    (initial (R := R) σ) (endpoint σ) i
  change character (R := R)
    ((multilinearEval P hP) (TuplePaths.link (initial σ) (endpoint σ) i)) = 0
  rw [h, map_sub]
  simp only [multilinearEval_apply]
  rw [character_frame P hP σ i (Nat.le_of_lt i.isLt),
    character_frame P hP σ (i + 1) i.isLt, sub_self]

theorem character_row (P : Algebra R (Fin (k + 1)))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset (Fin (k + 1))) = Finset.univ.val) :
    character (associativeEval row P) =
      ∑ σ : Equiv.Perm (Fin (k + 1)),
        omega (R := R) (k + 1) (word σ) * rename σ P (word 1) := by
  have h := eval_row ((character (R := R)).compMultilinearMap (multilinearEval P hP))
  simp only [LinearMap.compMultilinearMap_apply] at h
  change character (R := R) ((multilinearEval P hP) row) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro σ _
  change omega (R := R) (k + 1) (word σ) *
    character (associativeEval (initial σ) P) = _
  congr 1
  simpa only [TuplePaths.frame_zero] using character_frame P hP σ 0 (Nat.zero_le _)

theorem associativeEval_expand {X A : Type*} [Ring A] [_root_.Algebra R A]
    (f : X → A) (t : FreeMagma X) :
    associativeEval f (Dynkin.expand (R := R) t) = Dynkin.eval f t := by
  change (associativeEval f).toLieHom (Dynkin.eval generator t) = _
  rw [Dynkin.eval_natural]
  congr 1
  funext i
  simp [generator]

/-- The row has the universal Dynkin coefficient; every link has coefficient zero. -/
theorem character_tuple (a : Index k) (t : FreeMagma (Fin (k + 1)))
    (ht : Dynkin.weight (fun i : Fin (k + 1) => ({i} : Multiset (Fin (k + 1)))) t =
      Finset.univ.val) :
    character (Dynkin.eval (tuple (R := R) a) t) =
      if a = none then (k + 1) • Dynkin.expand (R := R) t (word 1) else 0 := by
  classical
  have hs (xs) (hx : xs ∈ (Dynkin.expand (R := R) t).support) :
      (xs.toList : Multiset (Fin (k + 1))) = Finset.univ.val :=
    (Dynkin.multiset_of_mem_expand_support t xs hx).trans ht
  rw [← associativeEval_expand (R := R)]
  cases a with
  | none =>
    rw [if_pos rfl]
    exact (character_row _ hs).trans (row_character t ht)
  | some a =>
    rw [if_neg (by simp)]
    exact character_link _ hs a.1 a.2

theorem character_witness :
    character (associativeEval (old (R := R)) (omega (R := R) (k + 1))) = 1 := by
  rw [character_old, omega_coefficient]

/-- Every tuple input has positive word length, including the row's linear combination. -/
theorem tuple_mem_length_one (a : Index k) (i : Fin (k + 1)) :
    tuple (R := R) a i ∈ lengthAtLeast 1 := by
  classical
  have htail (j : Fin (k + 1)) : tail (R := R) j ∈ lengthAtLeast 1 := WordLength.generator_mem _
  have hprivate (σ : Equiv.Perm (Fin (k + 1))) :
      privateLetter (R := R) σ ∈ lengthAtLeast 1 := WordLength.generator_mem _
  have hold (j : Fin (k + 1)) : old (R := R) j ∈ lengthAtLeast 1 := WordLength.generator_mem _
  have hini (σ : Equiv.Perm (Fin (k + 1))) (j : Fin (k + 1)) :
      initial (R := R) σ j ∈ lengthAtLeast 1 := by
    by_cases hj : j = Fin.last k
    · subst j
      simpa only [initial, Function.update_self] using hprivate σ
    · simpa only [initial, Function.update_of_ne hj] using htail j
  cases a with
  | none =>
    by_cases hi : i = Fin.last k
    · subst i
      simp only [tuple, row, Function.update_self]
      exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (hprivate σ)
    · simpa only [tuple, row, Function.update_of_ne hi] using htail i
  | some a =>
    obtain ⟨σ, j⟩ := a
    by_cases hij : i = j
    · subst i
      simp only [tuple, TuplePaths.link, Function.update_self]
      exact Submodule.sub_mem _ (hini σ j) (hold (σ j))
    · simp only [tuple, TuplePaths.link, Function.update_of_ne hij, TuplePaths.frame]
      split_ifs
      · exact hold (σ i)
      · exact hini σ i

/-- The character cannot detect words longer than its ordered target word. -/
theorem character_zero_of_length {P : Algebra R (Alphabet k)} {n : ℕ}
    (hP : P ∈ lengthAtLeast n) (hn : k + 1 < n) : character P = 0 := by
  have hlen : (word (1 : Equiv.Perm (Fin (k + 1)))).toList.length < n := by
    simpa only [word, FreeMonoid.toList_ofList, List.length_ofFn] using hn
  have hp : oldProjection P ∈ lengthAtLeast n := by
    apply WordLength.substitution_mem _ _ hP
    intro x
    cases x with
    | inl x => exact WordLength.generator_mem x
    | inr x => exact Submodule.zero_mem _
  have hc (σ : Equiv.Perm (Fin (k + 1))) (b : Bool) :
      collapse σ b P ∈ lengthAtLeast n := by
    apply WordLength.substitution_mem _ _ hP
    intro x
    rcases x with x | (x | τ)
    · exact WordLength.generator_mem x
    · exact WordLength.generator_mem (σ x)
    · dsimp only [Sum.elim_inr]
      split_ifs
      · exact WordLength.generator_mem _
      · exact Submodule.zero_mem _
  rw [character_apply, WordLength.coefficient_zero hp _ hlen, zero_add]
  apply Finset.sum_eq_zero
  intro σ _
  rw [WordLength.coefficient_zero (hc σ true) _ hlen,
    WordLength.coefficient_zero (hc σ false) _ hlen, sub_self]

end

end DimTor.Lie.nTor.TupleRelation
