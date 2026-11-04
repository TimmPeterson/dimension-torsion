import DimTor.Lie.pTor.WordCharacters
import DimTor.Lie.pTor.Substitution
import Mathlib.Data.List.Basic

/-!
# Characters supported on old words and on a marked prefix

The prefix `v₀ vⱼ` represents the bracket `[v₀,vⱼ]`. Its coefficient
recovers any prescribed additive character after successive old inputs.
-/

namespace DimTor.Lie.pTor.PrefixCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w z

variable {R : Type u} [CommRing R] {A : Type v} {B : Type w}
variable {M : Type z} [AddCommGroup M] [Module R M]

open WordCharacters

def oldList : List (A ⊕ B) → Option (List A)
  | [] => some []
  | .inl a :: xs => (oldList xs).map (a :: ·)
  | .inr _ :: _ => none

@[simp]
theorem oldList_map (xs : List A) : oldList (xs.map (Sum.inl : A → A ⊕ B)) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [oldList, ih]

theorem oldList_eq_some (xs : List (A ⊕ B)) (ys : List A) :
    oldList xs = some ys ↔ xs = ys.map Sum.inl := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [oldList]
  | cons a xs ih =>
    cases a with
    | inr b => cases ys <;> simp [oldList]
    | inl a =>
      cases ys with
      | nil => simp [oldList]
      | cons b ys =>
        simp only [oldList, Option.map_eq_some_iff, List.map_cons, List.cons.injEq,
          Sum.inl.injEq]
        constructor
        · rintro ⟨zs, hz, he⟩
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨rfl, (ih _).mp hz⟩
        · rintro ⟨rfl, he⟩
          exact ⟨ys, (ih _).mpr he, rfl, rfl⟩

def oldWord (f : List A → M) (xs : List (A ⊕ B)) : M :=
  (oldList xs).elim 0 f

@[simp]
theorem oldWord_map (f : List A → M) (xs : List A) :
    oldWord f (xs.map (Sum.inl : A → A ⊕ B)) = f xs := by
  simp [oldWord]

theorem oldWord_eq_zero (f : List A → M) (xs : List (A ⊕ B))
    (h : ¬ ∃ ys : List A, xs = ys.map Sum.inl) : oldWord f xs = 0 := by
  unfold oldWord
  cases he : oldList xs with
  | none => rfl
  | some ys => exact (h ⟨ys, (oldList_eq_some xs ys).mp he⟩).elim

def markedWord (F : B → List A → M) : List (A ⊕ Option B) → M
  | .inr none :: .inr (some j) :: xs => oldWord (F j) xs
  | _ => 0

@[simp]
theorem markedWord_map (F : B → List A → M) (xs : List A) :
    markedWord F (xs.map Sum.inl) = 0 := by
  cases xs <;> rfl

@[simp]
theorem markedWord_prefix (F : B → List A → M) (j : B) (xs : List A) :
    markedWord F (.inr none :: .inr (some j) :: xs.map Sum.inl) = F j xs :=
  oldWord_map _ _

theorem markedWord_nonzero_shape (F : B → List A → M)
    (xs : List (A ⊕ Option B)) (h : markedWord F xs ≠ 0) :
    ∃ (j : B) (ys : List A), xs = .inr none :: .inr (some j) :: ys.map Sum.inl := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons a xs =>
    cases a with
    | inl a => exact (h rfl).elim
    | inr b =>
      cases b with
      | some b => exact (h rfl).elim
      | none =>
        cases xs with
        | nil => exact (h rfl).elim
        | cons b xs =>
          cases b with
          | inl a => exact (h rfl).elim
          | inr b =>
            cases b with
            | none => exact (h rfl).elim
            | some b =>
              by_contra hn
              apply h
              apply oldWord_eq_zero
              rintro ⟨ys, rfl⟩
              exact hn ⟨b, ys, rfl⟩

theorem oldList_append (xs ys : List (A ⊕ B)) :
    oldList (xs ++ ys) = (oldList xs).bind (fun as => (oldList ys).map (as ++ ·)) := by
  induction xs with
  | nil => simp [oldList]
  | cons a xs ih =>
    cases a <;> simp [oldList, ih, Option.bind_map, Option.map_bind, Function.comp_def]

theorem oldWord_append_old (f : List A → M) (xs : List (A ⊕ B)) (a : A) :
    oldWord f (xs ++ [.inl a]) = oldWord (fun ys => f (ys ++ [a])) xs := by
  simp only [oldWord, oldList_append, oldList, Option.map_some]
  cases oldList xs <;> rfl

theorem markedWord_append_old (F : B → List A → M)
    (xs : List (A ⊕ Option B)) (a : A) :
    markedWord F (xs ++ [.inl a]) =
      markedWord (fun j ys => F j (ys ++ [a])) xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | inl x => rfl
    | inr x =>
      cases x with
      | some x => rfl
      | none =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          cases y with
          | inl y => rfl
          | inr y =>
            cases y with
            | none => rfl
            | some j => exact oldWord_append_old _ _ _

theorem marked_linear_lie_old (F : B → List A → M)
    (P : Algebra R (A ⊕ Option B)) (a : A) :
    linear (R := R) (markedWord F) ⁅P, generator (R := R) (.inl a)⁆ =
      linear (R := R) (markedWord (fun j ys => F j (ys ++ [a]))) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [add_lie, map_add, ih, ih']
  | single xs r =>
    simp only [LieRing.of_associative_ring_bracket, generator,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, map_sub, linear_single,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    rw [markedWord_append_old]
    simp only [markedWord, smul_zero, sub_zero]

theorem marked_linear_wordAction_old (F : B → List A → M)
    (xs : List A) (P : Algebra R (A ⊕ Option B)) :
    linear (R := R) (markedWord F)
      (Dynkin.wordAction (R := R) (generator (R := R)) (xs.map Sum.inl) P) =
        linear (R := R) (markedWord (fun j ys => F j (ys ++ xs))) P := by
  induction xs generalizing P F with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, Dynkin.wordAction_cons, ih, marked_linear_lie_old]
    simp only [List.append_assoc, List.singleton_append]

theorem marked_linear_marked_action (F : B → List A → M)
    (j : B) (xs : List A) :
    linear (R := R) (markedWord F)
      (Dynkin.wordAction (R := R) (generator (R := R)) (xs.map Sum.inl)
        ⁅generator (R := R) (.inr none : A ⊕ Option B),
          generator (R := R) (.inr (some j))⁆) = F j xs := by
  rw [marked_linear_wordAction_old]
  simp [LieRing.of_associative_ring_bracket, generator, markedWord, oldWord, oldList]

def auxWeight : A ⊕ B → ℕ
  | .inl _ => 0
  | .inr _ => 1

def auxDegree (s : Multiset (A ⊕ B)) : ℕ := (s.map auxWeight).sum

@[simp]
theorem auxDegree_add (s t : Multiset (A ⊕ B)) :
    auxDegree (s + t) = auxDegree s + auxDegree t := by
  simp [auxDegree]

@[simp]
theorem auxDegree_old_map (xs : List A) :
    auxDegree (xs.map (Sum.inl : A → A ⊕ B) : Multiset (A ⊕ B)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [auxDegree, auxWeight] using ih

theorem auxDegree_zero_iff (xs : List (A ⊕ B)) :
    auxDegree (xs : Multiset (A ⊕ B)) = 0 ↔ ∃ ys : List A, xs = ys.map Sum.inl := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩
  | cons a xs ih =>
    cases a with
    | inl a =>
      have he : auxDegree (A := A) (B := B) (Sum.inl a :: xs) =
          auxDegree (xs : Multiset (A ⊕ B)) := by simp [auxDegree, auxWeight]
      rw [he, ih]
      constructor
      · rintro ⟨ys, rfl⟩
        exact ⟨a :: ys, rfl⟩
      · rintro ⟨ys, he⟩
        cases ys with
        | nil => simp at he
        | cons b ys => exact ⟨ys, (List.cons.inj he).2⟩
    | inr b =>
      constructor
      · intro h
        change 1 + auxDegree (xs : Multiset (A ⊕ B)) = 0 at h
        omega
      · rintro ⟨ys, he⟩
        cases ys <;> simp at he

theorem oldWord_zero_of_auxDegree (f : List A → M) (xs : List (A ⊕ B))
    (h : auxDegree (xs : Multiset (A ⊕ B)) ≠ 0) : oldWord f xs = 0 :=
  oldWord_eq_zero f xs (fun he => h ((auxDegree_zero_iff xs).mpr he))

theorem markedWord_zero_of_auxDegree (F : B → List A → M)
    (xs : List (A ⊕ Option B))
    (h : auxDegree (xs : Multiset (A ⊕ Option B)) ≠ 2) : markedWord F xs = 0 := by
  by_contra hn
  obtain ⟨j, ys, rfl⟩ := markedWord_nonzero_shape F xs hn
  apply h
  change 1 + (1 + auxDegree (A := A) (B := Option B)
    (ys.map (Sum.inl : A → A ⊕ Option B))) = 2
  rw [auxDegree_old_map]

theorem old_linear_marked_action (f : List A → M) (j : B)
    (xs : List (A ⊕ Option B)) :
    linear (R := R) (oldWord f) (Dynkin.wordAction (R := R) (generator (R := R)) xs
      ⁅generator (R := R) (.inr none : A ⊕ Option B),
        generator (R := R) (.inr (some j))⁆) = 0 := by
  apply linear_zero_of_support
  intro ys hy
  apply oldWord_zero_of_auxDegree
  have he := congrArg auxDegree (multiset_wordAction (R := R) (X := A ⊕ Option B)
    (.mul (.of (.inr none)) (.of (.inr (some j)))) xs ys hy)
  simp only [Dynkin.weight, auxDegree_add] at he
  change auxDegree (ys.toList : Multiset (A ⊕ Option B)) =
    1 + 1 + auxDegree (A := A) (B := Option B) xs at he
  omega

theorem marked_linear_marked_action_with_aux (F : B → List A → M) (j : B)
    (xs : List (A ⊕ Option B))
    (hx : auxDegree (xs : Multiset (A ⊕ Option B)) ≠ 0) :
    linear (R := R) (markedWord F) (Dynkin.wordAction (R := R) (generator (R := R)) xs
      ⁅generator (R := R) (.inr none : A ⊕ Option B),
        generator (R := R) (.inr (some j))⁆) = 0 := by
  apply linear_zero_of_support
  intro ys hy
  apply markedWord_zero_of_auxDegree
  have he := congrArg auxDegree (multiset_wordAction (R := R) (X := A ⊕ Option B)
    (.mul (.of (.inr none)) (.of (.inr (some j)))) xs ys hy)
  simp only [Dynkin.weight, auxDegree_add] at he
  change auxDegree (ys.toList : Multiset (A ⊕ Option B)) =
    1 + 1 + auxDegree (A := A) (B := Option B) xs at he
  omega

theorem old_linear_old_action_with_aux (f : List A → M) (i : A)
    (xs : List (A ⊕ Option B))
    (hx : auxDegree (xs : Multiset (A ⊕ Option B)) ≠ 0) :
    linear (R := R) (oldWord f) (Dynkin.wordAction (R := R) (generator (R := R)) xs
      (generator (R := R) (.inl i))) = 0 := by
  apply linear_zero_of_support
  intro ys hy
  apply oldWord_zero_of_auxDegree
  have he := congrArg auxDegree
    (multiset_wordAction (R := R) (X := A ⊕ Option B) (.of (.inl i)) xs ys hy)
  have he' : auxDegree (ys.toList : Multiset (A ⊕ Option B)) =
      auxDegree (A := A) (B := Option B) xs := by
    simpa [Dynkin.weight, auxDegree, auxWeight] using he
  exact he'.trans_ne hx

theorem marked_linear_old_action (F : B → List A → M) (i : A) (xs : List A) :
    linear (R := R) (markedWord F) (Dynkin.wordAction (R := R) (generator (R := R))
      (xs.map Sum.inl) (generator (R := R) (.inl i))) = 0 := by
  rw [marked_linear_wordAction_old]
  simp [generator, markedWord]

/-- A period attached to any old input annihilates every marked coefficient
of a bracket containing that input, regardless of the other generators. -/
theorem marked_linear_old_action_annihilated (F : B → List A → M) (i : A) (a : R)
    (hF : ∀ j ys, i ∈ ys → a • F j ys = 0) (xs : List (A ⊕ Option B)) :
    a • linear (R := R) (markedWord F)
      (Dynkin.wordAction (R := R) (generator (R := R)) xs (generator (R := R) (.inl i))) = 0 := by
  let G : List (A ⊕ Option B) → M := fun ys => a • markedWord F ys
  have hG (P : Algebra R (A ⊕ Option B)) : linear (R := R) G P =
      a • linear (R := R) (markedWord F) P := by
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P Q ih ih' => simp only [map_add, ih, ih', smul_add]
    | single ys r => simp only [linear_single, G]; exact smul_comm _ _ _
  rw [← hG]
  apply linear_zero_of_support
  intro ys hy
  by_cases hz : markedWord F ys.toList = 0
  · simp [G, hz]
  obtain ⟨j, zs, he⟩ := markedWord_nonzero_shape F ys.toList hz
  have hm : (.inl i : A ⊕ Option B) ∈ (ys.toList : Multiset (A ⊕ Option B)) := by
    rw [multiset_wordAction (R := R) (X := A ⊕ Option B) (.of (.inl i)) xs ys hy]
    simp [Dynkin.weight]
  have hi : i ∈ zs := by simpa [he] using hm
  simpa only [G, he, markedWord_prefix] using hF j zs hi

theorem linear_old_substitution (f : List A → M) (P : Algebra R A) :
    linear (R := R) (oldWord (B := B) f)
      (associativeEval (fun a => generator (R := R) (Sum.inl a : A ⊕ B)) P) =
        linear (R := R) f P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih']
  | single xs r =>
    rw [show (fun a => generator (R := R) (Sum.inl a : A ⊕ B)) =
      (fun a => MonoidAlgebra.single (FreeMonoid.of (Sum.inl a : A ⊕ B)) (1 : R)) from rfl,
      associativeEval_generators_single]
    simp only [linear_single, FreeMonoid.toList_map, oldWord_map]

theorem linear_marked_substitution (F : B → List A → M) (P : Algebra R A) :
    linear (R := R) (markedWord F)
      (associativeEval (fun a => generator (R := R) (Sum.inl a : A ⊕ Option B)) P) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih', add_zero]
  | single xs r =>
    rw [show (fun a => generator (R := R) (Sum.inl a : A ⊕ Option B)) =
      (fun a => MonoidAlgebra.single (FreeMonoid.of (Sum.inl a : A ⊕ Option B)) (1 : R)) from rfl,
      associativeEval_generators_single]
    simp only [linear_single, FreeMonoid.toList_map, markedWord_map, smul_zero]

theorem old_wordAction_substitution (xs : List A) (P : Algebra R A) :
    associativeEval (fun a => generator (R := R) (Sum.inl a : A ⊕ B))
      (Dynkin.wordAction (R := R) (generator (R := R)) xs P) =
    Dynkin.wordAction (R := R) (generator (R := R)) (xs.map Sum.inl)
      (associativeEval (fun a => generator (R := R) (Sum.inl a : A ⊕ B)) P) := by
  induction xs generalizing P with
  | nil => rfl
  | cons a xs ih =>
    simp only [Dynkin.wordAction_cons, List.map_cons, ih]
    congr 1
    rw [← AlgHom.coe_toLieHom, LieHom.map_lie]
    congr 1
    simp [generator]

theorem old_linear_old_action (f : List A → M) (i : A) (xs : List A) :
    linear (R := R) (oldWord (B := B) f)
      (Dynkin.wordAction (R := R) (generator (R := R)) (xs.map Sum.inl)
        (generator (R := R) (Sum.inl i : A ⊕ B))) =
      linear (R := R) f (Dynkin.wordAction (R := R) (generator (R := R)) xs
        (generator (R := R) i)) := by
  have hi : associativeEval (fun a => generator (R := R) (Sum.inl a : A ⊕ B))
      (generator (R := R) i) = generator (R := R) (Sum.inl i : A ⊕ B) :=
    by simp [generator]
  rw [← hi, ← old_wordAction_substitution, linear_old_substitution]

def character (f : List A → M) (F : B → List A → M) :
    FreeLieAlgebra R (A ⊕ Option B) →ₗ[R] M :=
  ((linear (oldWord f)) + linear (markedWord F)).comp expansion.toLinearMap

theorem character_wordAction (f : List A → M) (F : B → List A → M)
    (xs : List (A ⊕ Option B)) (z : FreeLieAlgebra R (A ⊕ Option B)) :
    character f F (Dynkin.wordAction (R := R) (FreeLieAlgebra.of R) xs z) =
      linear (R := R) (oldWord f)
        (Dynkin.wordAction (R := R) (generator (R := R)) xs (expansion z)) +
      linear (R := R) (markedWord F)
        (Dynkin.wordAction (R := R) (generator (R := R)) xs (expansion z)) := by
  simp only [character, LinearMap.comp_apply, LinearMap.add_apply,
    LieHom.coe_toLinearMap, expansion_wordAction]

theorem character_root_action (f : List A → M) (F : B → List A → M)
    (i : A) (j : B) (a : R)
    (hf : ∀ ys : List A, a • linear (R := R) f
      (Dynkin.wordAction (R := R) (generator (R := R)) ys (generator (R := R) i)) = F j ys)
    (hF : ∀ k ys, i ∈ ys → a • F k ys = 0) (xs : List (A ⊕ Option B)) :
    character f F (Dynkin.wordAction (R := R) (FreeLieAlgebra.of R) xs
      (a • FreeLieAlgebra.of R (.inl i : A ⊕ Option B) -
        ⁅FreeLieAlgebra.of R (.inr none : A ⊕ Option B),
          FreeLieAlgebra.of R (.inr (some j))⁆)) = 0 := by
  rw [character_wordAction]
  simp only [map_sub, map_smul, LieHom.map_lie, expansion_of]
  rw [old_linear_marked_action]
  by_cases hx : auxDegree (xs : Multiset (A ⊕ Option B)) = 0
  · obtain ⟨ys, rfl⟩ := (auxDegree_zero_iff xs).mp hx
    rw [old_linear_old_action, marked_linear_old_action, marked_linear_marked_action, hf]
    simp
  · rw [old_linear_old_action_with_aux f i xs hx,
      marked_linear_marked_action_with_aux F j xs hx,
      marked_linear_old_action_annihilated F i a hF xs]
    simp

end

end DimTor.Lie.pTor.PrefixCharacters
