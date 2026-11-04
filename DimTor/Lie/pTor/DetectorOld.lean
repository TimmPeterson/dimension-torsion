import DimTor.Lie.pTor.DetectorColumns
import DimTor.Lie.pTor.CompressionDescent

/-! # The old-word character and the root identities -/

namespace DimTor.Lie.pTor.Detector

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Seed.RankThree RootTable WordCharacters

def oldValue (n : ℕ) (xs : List (Old n)) : Value n :=
  if xs.length = n + 2 then
    rowCharacter n (blocks (xs : Multiset (Old n)))
      (fun i => HeadTail.word (R := ℤ) i (xs.map Prod.snd))
  else 0

theorem oldValue_length (n : ℕ) (xs : List (Old n)) (hx : xs.length ≠ n + 2) :
    oldValue n xs = 0 := if_neg hx

theorem old_linear_homogeneous (n : ℕ) (d : Multiset (Old n))
    (P : Algebra ℤ (Old n)) (hP : ∀ ys ∈ P.support, (ys.toList : Multiset (Old n)) = d) :
    linear (R := ℤ) (oldValue n) P =
      if d.card = n + 2 then rowCharacter n (blocks d) (HeadTail.collapsedRow Prod.snd P) else 0 := by
  by_cases hd : d.card = n + 2
  · rw [if_pos hd]
    calc
      linear (R := ℤ) (oldValue n) P =
          linear (R := ℤ) (fun xs => rowCharacter n (blocks d)
            (fun i => HeadTail.word (R := ℤ) i (xs.map Prod.snd))) P := by
        apply linear_eq_of_support
        intro ys hy
        have hlen : ys.toList.length = n + 2 := by
          simpa only [hd] using congrArg Multiset.card (hP ys hy)
        simp only [oldValue, if_pos hlen, hP ys hy]
      _ = _ := HeadTail.linear_collapsedRow Prod.snd (rowCharacter n (blocks d)) P
  · rw [if_neg hd]
    apply linear_zero_of_support
    intro ys hy
    apply oldValue_length
    have hlen : ys.toList.length = d.card := congrArg Multiset.card (hP ys hy)
    exact hlen.trans_ne hd

theorem old_linear_generator (n : ℕ) (i : Old n) :
    linear (R := ℤ) (oldValue n) (generator (R := ℤ) i) = 0 := by
  rw [generator, linear_single, one_smul]
  exact oldValue_length n [i] (by simp)

theorem old_linear_action (n : ℕ) (i j : Old n) (xs : List (Old n)) :
    linear (R := ℤ) (oldValue n)
      (Dynkin.wordAction (R := ℤ) (generator (R := ℤ)) (j :: xs) (generator (R := ℤ) i)) =
      if xs.length = n then rowCharacter n (blocks (i :: j :: xs : List (Old n)))
        (Seed.bracketRow i.2 j.2 (tailPolynomial xs)) else 0 := by
  rw [Dynkin.wordAction_cons]
  have hP (ys : FreeMonoid (Old n)) (hy : ys ∈
      (Dynkin.wordAction (R := ℤ) (generator (R := ℤ)) xs
        ⁅generator (R := ℤ) i, generator (R := ℤ) j⁆).support) :
      (ys.toList : Multiset (Old n)) = (i :: j :: xs : List (Old n)) := by
    simpa [Dynkin.weight, add_assoc] using
      multiset_wordAction (R := ℤ) (.mul (.of i) (.of j)) xs ys hy
  rw [old_linear_homogeneous n (i :: j :: xs : List (Old n)) _ hP,
    HeadTail.collapsedRow_wordAction_bracket, ← tailPolynomial_eq_prod]
  have he : (i :: j :: xs : Multiset (Old n)).card = n + 2 ↔ xs.length = n := by
    simp only [Multiset.coe_card, List.length_cons]
    omega
  simp only [he]

set_option maxHeartbeats 800000 in
theorem root_identity (n : ℕ) (i : Old n) (xs : List (Old n)) :
    (n + 2 : ℤ) ^ CompressedPresentation.rootExponent i.1 •
      linear (R := ℤ) (oldValue n)
        (Dynkin.wordAction (R := ℤ) (generator (R := ℤ)) xs (generator (R := ℤ) i)) =
      columnCharacter n xs (RootPresentation.alpha i.1 i.2) := by
  cases xs with
  | nil => rw [Dynkin.wordAction_nil, old_linear_generator, smul_zero]; rfl
  | cons j xs =>
    rcases j with ⟨b, u⟩
    rw [old_linear_action]
    by_cases hx : xs.length = n
    · rw [if_pos hx, columnCharacter_cons_apply n b u xs hx]
      rcases i with ⟨a, i⟩
      cases a with
      | none =>
        simp only [blocks_cons_top, rowCharacter_apply, RootPresentation.freeCharacter_alpha_top,
          CompressedPresentation.rootExponent, zsmul_eq_mul, Int.cast_pow, Int.cast_add,
          Int.cast_natCast, Int.cast_ofNat]
        simpa only [columnProbe, rowProbe_apply] using top_oldProbe (κ := width n)
          (n + 2 : Value n) (fun a => columnProbe n u xs i a)
          (blocks ((b, u) :: xs : List (Old n)))
      | some r =>
        simp only [blocks_cons_lower, rowCharacter_apply, RootPresentation.freeCharacter_alpha_lower,
          CompressedPresentation.rootExponent, zsmul_eq_mul, Int.cast_pow, Int.cast_add,
          Int.cast_natCast, Int.cast_ofNat]
        simpa only [columnProbe, rowProbe_apply] using lower_oldProbe (κ := width n)
          (n + 2 : Value n) (fun a => columnProbe n u xs i a) r
          (blocks ((b, u) :: xs : List (Old n)))
    · simp only [if_neg hx, smul_zero, columnCharacter, LinearMap.zero_apply]

def freeCharacter (n : ℕ) :
    CompressedPresentation.Free (Fin 3) (width n) →ₗ[ℤ] Value n :=
  CompressionDescent.character (oldValue n) (columnCharacter n)

theorem ideal_le_ker (n : ℕ) :
    (CompressedPresentation.ideal (n + 2) (family n)).toSubmodule ≤ LinearMap.ker (freeCharacter n) := by
  apply CompressionDescent.ideal_le_ker (n + 2) (family n) (oldValue n) (columnCharacter n)
  · intro i xs
    simpa only [Nat.cast_add, Nat.cast_ofNat] using root_identity n i xs
  · intro i xs hi j
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      columnCharacter_period n i xs hi (Finsupp.single j 1)
  · exact columnCharacter_relations n
  · intro xs hx
    exact oldValue_length n xs (by omega)
  · intro xs hx
    exact columnCharacter_length n xs (by omega)

/-- The detecting linear character on the actual compressed Lie quotient. -/
def character (n : ℕ) :
    CompressedPresentation.Ring (n + 2) (family n) →ₗ[ℤ] Value n :=
  (CompressedPresentation.ideal (n + 2) (family n)).toSubmodule.liftQ
    (freeCharacter n) (ideal_le_ker n)

@[simp]
theorem character_quotientMap (n : ℕ) (z : CompressedPresentation.Free (Fin 3) (width n)) :
    character n (CompressedPresentation.quotientMap (n + 2) (family n) z) = freeCharacter n z := rfl

end

end DimTor.Lie.pTor.Detector
