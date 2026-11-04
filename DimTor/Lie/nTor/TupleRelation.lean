import DimTor.Lie.nTor.UniversalDynkin
import DimTor.Lie.nTor.TuplePaths
import DimTor.Lie.pTor.MultilinearEvaluation

/-! # Encoding the universal Dynkin relation by linear tuples -/

namespace DimTor.Lie.nTor.TupleRelation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters PermutationWords UniversalDynkin
open scoped BigOperators

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Original letters, common tail letters, and one private letter per term. -/
abbrev Alphabet (k : ℕ) := Fin (k + 1) ⊕ (Fin (k + 1) ⊕ Equiv.Perm (Fin (k + 1)))

def old (i : Fin (k + 1)) : Algebra R (Alphabet k) := generator (Sum.inl i)

def tail (i : Fin (k + 1)) : Algebra R (Alphabet k) := generator (Sum.inr (Sum.inl i))

def privateLetter (σ : Equiv.Perm (Fin (k + 1))) : Algebra R (Alphabet k) :=
  generator (Sum.inr (Sum.inr σ))

def initial (σ : Equiv.Perm (Fin (k + 1))) : Fin (k + 1) → Algebra R (Alphabet k) :=
  Function.update tail (Fin.last k) (privateLetter σ)

def endpoint (σ : Equiv.Perm (Fin (k + 1))) : Fin (k + 1) → Algebra R (Alphabet k) :=
  old ∘ σ

def row : Fin (k + 1) → Algebra R (Alphabet k) :=
  Function.update tail (Fin.last k)
    (∑ σ : Equiv.Perm (Fin (k + 1)), omega (R := R) (k + 1) (word σ) • privateLetter σ)

/-- The row and the successive replacement tuples form one finite family. -/
abbrev Index (k : ℕ) := Option (Equiv.Perm (Fin (k + 1)) × Fin (k + 1))

def tuple : Index k → Fin (k + 1) → Algebra R (Alphabet k)
  | none => row
  | some (σ, i) => TuplePaths.link (initial σ) (endpoint σ) i

/-- Tuple entries are linear combinations of letters. -/
theorem tuple_mem (S : Submodule R (Algebra R (Alphabet k)))
    (hgen : ∀ x, generator x ∈ S) (a : Index k) (i : Fin (k + 1)) :
    tuple a i ∈ S := by
  classical
  have hini (σ : Equiv.Perm (Fin (k + 1))) (j : Fin (k + 1)) :
      initial (R := R) σ j ∈ S := by
    by_cases hj : j = Fin.last k
    · subst j
      simpa only [initial, Function.update_self] using hgen (Sum.inr (Sum.inr σ))
    · simpa only [initial, Function.update_of_ne hj] using hgen (Sum.inr (Sum.inl j))
  cases a with
  | none =>
    by_cases hi : i = Fin.last k
    · subst i
      simp only [tuple, row, Function.update_self]
      exact S.sum_mem fun σ _ => S.smul_mem _ (hgen (Sum.inr (Sum.inr σ)))
    · simpa only [tuple, row, Function.update_of_ne hi] using hgen (Sum.inr (Sum.inl i))
  | some a =>
    obtain ⟨σ, j⟩ := a
    by_cases hij : i = j
    · subst i
      simp only [tuple, TuplePaths.link, Function.update_self]
      exact S.sub_mem (hini σ j) (hgen (Sum.inl (σ j)))
    · simp only [tuple, TuplePaths.link, Function.update_of_ne hij, TuplePaths.frame]
      split_ifs
      · exact hgen (Sum.inl (σ i))
      · exact hini σ i

theorem tuple_linear_eq {M : Type*} [AddCommGroup M] [Module R M]
    (f g : Algebra R (Alphabet k) →ₗ[R] M)
    (h : ∀ x, f (generator x) = g (generator x)) (a : Index k) (i : Fin (k + 1)) :
    f (tuple a i) = g (tuple a i) := by
  have hm := tuple_mem (LinearMap.ker (f - g)) (fun x => by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using h x) a i
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hm

theorem eval_row {M : Type*} [AddCommGroup M] [Module R M]
    (F : MultilinearMap R (fun _ : Fin (k + 1) => Algebra R (Alphabet k)) M) :
    F row = ∑ σ : Equiv.Perm (Fin (k + 1)),
      omega (R := R) (k + 1) (word σ) • F (initial σ) := by
  classical
  rw [row, F.map_update_sum]
  simp only [F.map_update_smul, initial]

/-- Every multilinear operation satisfies the same tuple relation. -/
theorem relation {M : Type*} [AddCommGroup M] [Module R M]
    (F : MultilinearMap R (fun _ : Fin (k + 1) => Algebra R (Alphabet k)) M) :
    (∑ σ : Equiv.Perm (Fin (k + 1)),
        omega (R := R) (k + 1) (word σ) • F (endpoint σ)) =
      F (tuple none) - ∑ σ : Equiv.Perm (Fin (k + 1)),
        omega (R := R) (k + 1) (word σ) • ∑ i, F (tuple (some (σ, i))) := by
  simp only [tuple, TuplePaths.sum_map_link, smul_sub, Finset.sum_sub_distrib,
    eval_row]
  abel

/-- The associative relation expresses the original bracket as products of tuple inputs. -/
theorem associative_relation :
    associativeEval (old (R := R)) (omega (R := R) (k + 1)) =
      (List.ofFn (tuple (R := R) (k := k) none)).prod -
        ∑ σ : Equiv.Perm (Fin (k + 1)), omega (R := R) (k + 1) (word σ) •
          ∑ i, (List.ofFn (tuple (R := R) (some (σ, i)))).prod := by
  have he : associativeEval (old (R := R)) (omega (R := R) (k + 1)) =
      ∑ σ : Equiv.Perm (Fin (k + 1)), omega (R := R) (k + 1) (word σ) •
        (List.ofFn (endpoint (R := R) σ)).prod := by
    conv_lhs => rw [PermutationWords.expansion _ (omega_support (R := R))]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [associativeEval_single]
    congr 1
    simp only [word, FreeMonoid.toList_ofList, List.map_ofFn, endpoint]
  rw [he]
  exact relation (MultilinearMap.mkPiAlgebraFin R (k + 1) (Algebra R (Alphabet k)))

end

end DimTor.Lie.nTor.TupleRelation
