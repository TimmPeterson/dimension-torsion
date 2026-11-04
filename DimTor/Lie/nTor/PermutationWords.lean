import DimTor.Lie.pTor.Substitution
import DimTor.Lie.pTor.WordCharacters
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.NodupEquivFin

/-! # Permutations as words in distinct letters -/

namespace DimTor.Lie.nTor.PermutationWords

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor
open scoped BigOperators

variable {n : ℕ}

/-- The word obtained by listing the values of a permutation in order. -/
def word (σ : Equiv.Perm (Fin n)) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList (List.ofFn σ)

theorem word_injective : Function.Injective (word (n := n)) := by
  intro σ τ h
  apply Equiv.ext
  have he := List.ofFn_injective (congrArg FreeMonoid.toList h)
  exact congrFun he

theorem word_multiset (σ : Equiv.Perm (Fin n)) :
    ((word σ).toList : Multiset (Fin n)) = Finset.univ.val := by
  have h := σ.ofFn_comp_perm (id : Fin n → Fin n)
  have hm : (List.ofFn σ : Multiset (Fin n)) = (List.finRange n : Multiset (Fin n)) :=
    Quot.sound h
  exact hm

/-- Every word in which each letter occurs exactly once comes from a permutation. -/
theorem exists_word_of_multiset (xs : FreeMonoid (Fin n))
    (hxs : (xs.toList : Multiset (Fin n)) = Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), xs = word σ := by
  have hlen : xs.toList.length = n := by
    have h := congrArg Multiset.card hxs
    simpa using h
  have hnodup : xs.toList.Nodup := by
    change (xs.toList : Multiset (Fin n)).Nodup
    rw [hxs]
    exact Finset.univ.nodup
  have hmem (i : Fin n) : i ∈ xs.toList := by
    change i ∈ (xs.toList : Multiset (Fin n))
    rw [hxs]
    exact Finset.mem_univ i
  let e : Fin xs.toList.length ≃ Fin n :=
    List.Nodup.getEquivOfForallMemList xs.toList hnodup hmem
  let σ : Equiv.Perm (Fin n) := (finCongr hlen.symm).trans e
  refine ⟨σ, ?_⟩
  apply FreeMonoid.toList.injective
  change xs.toList = List.ofFn σ
  have h : List.ofFn (fun i : Fin xs.toList.length => σ (Fin.cast hlen i)) = xs.toList := by
    simpa only [σ, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
      List.Nodup.getEquivOfForallMemList_apply] using List.ofFn_get xs.toList
  simpa only [List.ofFn_congr hlen] using h.symm

theorem map_word (σ τ : Equiv.Perm (Fin n)) :
    FreeMonoid.map σ (word τ) = word (σ * τ) := by
  apply FreeMonoid.toList.injective
  simp only [word, FreeMonoid.toList_map, FreeMonoid.toList_ofList, List.map_ofFn]
  rfl

theorem map_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (FreeMonoid.map σ) := by
  apply Function.LeftInverse.injective (g := FreeMonoid.map σ.symm)
  intro xs
  apply FreeMonoid.toList.injective
  simpa only [FreeMonoid.toList_map, List.map_map, Function.comp_def,
    Equiv.symm_apply_apply] using List.map_id xs.toList

variable {R : Type*} [CommRing R]

open WordCharacters

/-- Relabel the letters of an associative polynomial by a permutation. -/
def rename (σ : Equiv.Perm (Fin n)) : Algebra R (Fin n) →ₐ[R] Algebra R (Fin n) :=
  associativeEval (fun i => generator (σ i))

theorem rename_eq_mapDomain (σ : Equiv.Perm (Fin n)) (P : Algebra R (Fin n)) :
    rename σ P = Finsupp.mapDomain (FreeMonoid.map σ) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hp hq => simp only [map_add, Finsupp.mapDomain_add, hp, hq]
  | single xs r =>
    exact (associativeEval_generators_single σ xs r).trans
      (Finsupp.mapDomain_single).symm

theorem rename_apply (σ : Equiv.Perm (Fin n)) (P : Algebra R (Fin n))
    (xs : FreeMonoid (Fin n)) : rename σ P (FreeMonoid.map σ xs) = P xs := by
  rw [rename_eq_mapDomain]
  exact Finsupp.mapDomain_apply (map_injective σ) P xs

theorem rename_coefficient (σ : Equiv.Perm (Fin n)) (P : Algebra R (Fin n)) :
    rename σ P (word 1) = P (word σ⁻¹) := by
  have h := rename_apply σ P (word σ⁻¹)
  simpa only [map_word, mul_inv_cancel] using h

/-- The permutation words form a basis of the squarefree multidegree. -/
theorem expansion (P : Algebra R (Fin n))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset (Fin n)) = Finset.univ.val) :
    P = ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (word σ) (P (word σ)) := by
  classical
  ext xs
  change P xs = (∑ σ : Equiv.Perm (Fin n), Finsupp.single (word σ) (P (word σ))) xs
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases hx : ∃ σ : Equiv.Perm (Fin n), xs = word σ
  · obtain ⟨σ, rfl⟩ := hx
    simp only [word_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have hp : P xs = 0 := by
      by_contra hne
      exact hx (exists_word_of_multiset xs (hP xs (Finsupp.mem_support_iff.mpr hne)))
    rw [hp]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    exact if_neg (fun h => hx ⟨σ, h.symm⟩)

/-- The coefficient of the identity in a product of two permutation-coordinate
vectors is unchanged by exchanging the factors. -/
theorem coefficient_pairing_comm (P Q : Algebra R (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), P (word σ) * Q (word σ⁻¹)) =
      ∑ σ : Equiv.Perm (Fin n), Q (word σ) * P (word σ⁻¹) := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), P (word σ⁻¹) * Q (word σ) := by
      simpa only [inv_inv] using
        Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
          (fun σ => P (word σ⁻¹) * Q (word σ))
    _ = _ := Finset.sum_congr rfl (fun σ _ => mul_comm _ _)

end

end DimTor.Lie.nTor.PermutationWords
