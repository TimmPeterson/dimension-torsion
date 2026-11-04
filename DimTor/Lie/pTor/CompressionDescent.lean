import DimTor.Lie.pTor.PrefixCharacters
import DimTor.Lie.pTor.CompressedPresentation

/-! # Descending a word character through the compressed presentation -/

namespace DimTor.Lie.pTor.CompressionDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

variable {X : Type u} [Fintype X] [DecidableEq X] {κ : ℕ}
variable {M : Type v} [AddCommGroup M]

open CompressedPresentation PrefixCharacters WordCharacters

def character (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M) : Free X κ →ₗ[ℤ] M :=
  PrefixCharacters.character f (fun j xs => H xs (Finsupp.single j 1))

omit [Fintype X] [DecidableEq X] in
theorem character_marked_action_old (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M)
    (j : RootPresentation.Generator X κ) (xs : List (Old X κ)) :
    character f H (Dynkin.wordAction (R := ℤ) (FreeLieAlgebra.of ℤ)
      (xs.map Sum.inl) (marked j)) = H xs (Finsupp.single j 1) := by
  rw [character, character_wordAction]
  simp only [marked, auxiliary, LieHom.map_lie, expansion_of]
  rw [old_linear_marked_action, marked_linear_marked_action, zero_add]

omit [Fintype X] [DecidableEq X] in
theorem character_marked_action_aux (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M)
    (j : RootPresentation.Generator X κ) (xs : List (Generator X κ))
    (hx : auxDegree (xs : Multiset (Generator X κ)) ≠ 0) :
    character f H (Dynkin.wordAction (R := ℤ) (FreeLieAlgebra.of ℤ) xs (marked j)) = 0 := by
  rw [character, character_wordAction]
  simp only [marked, auxiliary, LieHom.map_lie, expansion_of]
  rw [old_linear_marked_action, marked_linear_marked_action_with_aux _ j xs hx, add_zero]

omit [Fintype X] [DecidableEq X] in
theorem character_markedLinear_action_old (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M)
    (z : RootPresentation.Free X κ) (xs : List (Old X κ)) :
    character f H (Dynkin.wordAction (R := ℤ) (FreeLieAlgebra.of ℤ)
      (xs.map Sum.inl) (markedLinear z)) = H xs z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single j a =>
    simp only [markedLinear, Finsupp.linearCombination_single, map_smul,
      character_marked_action_old]
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

omit [Fintype X] [DecidableEq X] in
theorem character_markedLinear_action_aux (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M)
    (z : RootPresentation.Free X κ) (xs : List (Generator X κ))
    (hx : auxDegree (xs : Multiset (Generator X κ)) ≠ 0) :
    character f H (Dynkin.wordAction (R := ℤ) (FreeLieAlgebra.of ℤ) xs (markedLinear z)) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx' hy => simp only [map_add, hx', hy, add_zero]
  | single j a =>
    simp only [markedLinear, Finsupp.linearCombination_single, map_smul,
      character_marked_action_aux f H j xs hx, smul_zero]

omit [Fintype X] [DecidableEq X] in
theorem character_lcs (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M) (m : ℕ)
    (hf : ∀ xs, m < xs.length → f xs = 0)
    (hH : ∀ xs, m < xs.length + 2 → H xs = 0)
    (z : Free X κ) (hz : z ∈ LieModule.lowerCentralSeries ℤ (Free X κ) (Free X κ) m) :
    character f H z = 0 := by
  change linear (R := ℤ) (oldWord f) (expansion z) +
    linear (R := ℤ) (markedWord (fun j xs => H xs (Finsupp.single j 1))) (expansion z) = 0
  have ho (ys : List (Generator X κ)) (hy : m < ys.length) : oldWord f ys = 0 := by
    by_cases he : ∃ xs : List (Old X κ), ys = xs.map Sum.inl
    · obtain ⟨xs, rfl⟩ := he
      rw [oldWord_map]
      exact hf xs (by simpa using hy)
    · exact oldWord_eq_zero f ys he
  have hb (ys : List (Generator X κ)) (hy : m < ys.length) :
      markedWord (fun j xs => H xs (Finsupp.single j 1)) ys = 0 := by
    by_contra he
    obtain ⟨j, xs, rfl⟩ := markedWord_nonzero_shape _ ys he
    rw [markedWord_prefix, hH xs (by
      simp only [List.length_cons, List.length_map] at hy
      omega), LinearMap.zero_apply] at he
    exact he rfl
  rw [character_lowerCentralSeries _ m ho z hz, character_lowerCentralSeries _ m hb z hz,
    add_zero]

/-- The two word characters descend once the column characters satisfy the
additive relations, root identity, and periods of their old inputs. -/
theorem ideal_le_ker (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X)
    (f : List (Old X κ) → M)
    (H : List (Old X κ) → RootPresentation.Free X κ →ₗ[ℤ] M)
    (hroot : ∀ i : Old X κ, ∀ xs : List (Old X κ),
      (p : ℤ) ^ rootExponent i.1 • linear (R := ℤ) f
        (Dynkin.wordAction (R := ℤ) (generator (R := ℤ)) xs (generator (R := ℤ) i)) =
      H xs (RootPresentation.alpha i.1 i.2))
    (hperiod : ∀ (i : Old X κ) (xs : List (Old X κ)), i ∈ xs →
      ∀ j : RootPresentation.Generator X κ,
        (p : ℤ) ^ rootExponent i.1 • H xs (Finsupp.single j 1) = 0)
    (hrel : ∀ xs, RootPresentation.relations p C ≤ LinearMap.ker (H xs))
    (hf : ∀ xs, p + 1 < xs.length → f xs = 0)
    (hH : ∀ xs, p + 1 < xs.length + 2 → H xs = 0) :
    (ideal p C).toSubmodule ≤ LinearMap.ker (character f H) := by
  have hspan : (LieSubmodule.lieSpan ℤ (Free X κ)
      (Set.range (rootRelation (X := X) (κ := κ) p) ∪
        markedLinear '' (RootPresentation.relations p C : Set (RootPresentation.Free X κ)))).toSubmodule ≤
      LinearMap.ker (character f H) := by
    apply lieSpan_le_ker_of_wordAction
    rintro z (⟨i, rfl⟩ | ⟨y, hy, rfl⟩) xs
    · exact character_root_action f (fun j ys => H ys (Finsupp.single j 1)) i (.inl i)
        ((p : ℤ) ^ rootExponent i.1) (hroot i)
        (fun j ys hi => hperiod i ys hi j) xs
    · by_cases hx : auxDegree (xs : Multiset (Generator X κ)) = 0
      · obtain ⟨ys, rfl⟩ := (auxDegree_zero_iff xs).mp hx
        rw [character_markedLinear_action_old]
        exact hrel ys hy
      · exact character_markedLinear_action_aux f H y xs hx
  change _ ⊔ _ ≤ _
  exact sup_le hspan (fun z hz => character_lcs f H (p + 1) hf hH z hz)

end

end DimTor.Lie.pTor.CompressionDescent
