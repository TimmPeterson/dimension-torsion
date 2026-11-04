import DimTor.Lie.pTor.BlockPatterns
import DimTor.Lie.pTor.Seed.Character
import DimTor.Lie.pTor.HeadTailAction
import DimTor.Lie.pTor.CompressedPresentation
import Mathlib.Data.Multiset.Filter

/-! # The detecting character on bracket columns -/

namespace DimTor.Lie.pTor.Detector

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Seed.RankThree RootTable

abbrev Value (n : ℕ) := ZMod ((n + 2) ^ (4 * width n + 2))

abbrev Old (n : ℕ) := CompressedPresentation.Old (Fin 3) (width n)

theorem base_power_zero (n : ℕ) : (n + 2 : Value n) ^ (4 * width n + 2) = 0 := by
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    ZMod.natCast_pow_eq_zero_of_le (n + 2) (le_refl (4 * width n + 2))

def blocks {n : ℕ} (s : Multiset (Old n)) : Multiset (Fin (width n)) :=
  s.filterMap Prod.fst

@[simp]
theorem blocks_cons_top {n : ℕ} (i : Fin 3) (xs : List (Old n)) :
    blocks ((none, i) :: xs : List (Old n)) = blocks (xs : Multiset (Old n)) := by
  simp [blocks]

@[simp]
theorem blocks_cons_lower {n : ℕ} (r : Fin (width n)) (i : Fin 3) (xs : List (Old n)) :
    blocks ((some r, i) :: xs : List (Old n)) = r ::ₘ blocks (xs : Multiset (Old n)) := by
  simp [blocks]

def rowProbe (n : ℕ) (b : Option (Fin (width n))) :
    (Fin 3 → MvPolynomial (Fin 3) ℤ) →ₗ[ℤ] Value n :=
  (Int.castAddHom (Value n)).toIntLinearMap.comp (family n b).probe

@[simp]
theorem rowProbe_apply (n : ℕ) (b : Option (Fin (width n)))
    (z : Fin 3 → MvPolynomial (Fin 3) ℤ) :
    rowProbe n b z = ((family n b).probe z : ℤ) := rfl

def rowCharacter (n : ℕ) (s : Multiset (Fin (width n))) :
    (Fin 3 → MvPolynomial (Fin 3) ℤ) →ₗ[ℤ] Value n :=
  ((oldProbeLinear (n + 2 : Value n) s).restrictScalars ℤ).comp (LinearMap.pi (rowProbe n))

@[simp]
theorem rowCharacter_apply (n : ℕ) (s : Multiset (Fin (width n)))
    (z : Fin 3 → MvPolynomial (Fin 3) ℤ) :
    rowCharacter n s z = oldProbe (n + 2 : Value n)
      (fun b => ((family n b).probe z : ℤ)) s := by
  simp only [rowCharacter, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    oldProbeLinear_apply]
  rfl

def contextDegree {n : ℕ} (xs : List (Old n)) : Fin 3 →₀ ℕ :=
  ((xs.map Prod.snd : List (Fin 3)) : Multiset (Fin 3)).toFinsupp

theorem contextDegree_sum {n : ℕ} (xs : List (Old n)) :
    (contextDegree xs).sum (fun _ k => k) = xs.length := by
  change ((xs.map Prod.snd : List (Fin 3)) : Multiset (Fin 3)).toFinsupp.sum (fun _ => id) = _
  rw [Multiset.toFinsupp_sum_eq]
  exact List.length_map _

def tailPolynomial {n : ℕ} (xs : List (Old n)) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.monomial (contextDegree xs) 1

theorem tailPolynomial_eq_prod {n : ℕ} (xs : List (Old n)) :
    tailPolynomial xs = (xs.map (fun a => (MvPolynomial.X a.2 : MvPolynomial (Fin 3) ℤ))).prod := by
  simpa only [List.map_map, Function.comp_def] using
    (HeadTail.prod_X_eq_monomial (R := ℤ) (xs.map Prod.snd)).symm

def columnProbe (n : ℕ) (u : Fin 3) (xs : List (Old n))
    (i : Fin 3) (b : Option (Fin (width n))) : Value n :=
  rowProbe n b (Seed.bracketRow i u (tailPolynomial xs))

def columnCharacter (n : ℕ) :
    List (Old n) → RootPresentation.Free (Fin 3) (width n) →ₗ[ℤ] Value n
  | [] => 0
  | (b, u) :: xs => if xs.length = n then
      ((selector (blocks ((b, u) :: xs : List (Old n)))).restrictScalars ℤ).comp
        (LinearMap.pi (fun c => RootPresentation.freeCharacter (n + 2 : Value n)
          (columnProbe n u xs) c))
    else 0

theorem columnCharacter_cons_apply (n : ℕ) (b : Option (Fin (width n)))
    (u : Fin 3) (xs : List (Old n)) (hx : xs.length = n)
    (z : RootPresentation.Free (Fin 3) (width n)) :
    columnCharacter n ((b, u) :: xs) z =
      selector (blocks ((b, u) :: xs : List (Old n)))
        (fun c => RootPresentation.freeCharacter (n + 2 : Value n) (columnProbe n u xs) c z) := by
  simp only [columnCharacter, if_pos hx]
  rfl

theorem columnCharacter_length (n : ℕ) (xs : List (Old n))
    (h : xs.length ≠ n + 1) : columnCharacter n xs = 0 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rcases a with ⟨b, u⟩
    simp only [columnCharacter]
    rw [if_neg (by simp only [List.length_cons] at h; omega)]

theorem columnCharacter_relations (n : ℕ) (xs : List (Old n)) :
    RootPresentation.relations (n + 2) (family n) ≤ LinearMap.ker (columnCharacter n xs) := by
  intro z hz
  cases xs with
  | nil => rfl
  | cons a xs =>
    rcases a with ⟨b, u⟩
    by_cases hlen : xs.length = n
    · change columnCharacter n ((b, u) :: xs) z = 0
      rw [columnCharacter_cons_apply n b u xs hlen]
      have hq (d : Fin 3 →₀ ℕ) : ∃ v : Value n,
          (∑ i : Fin 3, (↑(((family n none).row i).coeff d) : Value n) * columnProbe n u xs i none) -
          ∑ r : Fin (width n), ∑ i : Fin 3,
            (↑(((family n (some r)).row i).coeff d) : Value n) * columnProbe n u xs i (some r) =
          (n + 2 : Value n) * v := by
        exact family_contract_coeff_cast n (contextDegree xs)
          ((contextDegree_sum xs).trans hlen) u d
      have hc (c : Column (Fin (width n))) :
          RootPresentation.freeCharacter (n + 2 : Value n) (columnProbe n u xs) c z = 0 := by
        have h := RootPresentation.relations_le_ker (R := Value n) (κ := width n) (n + 2)
          (ZMod.natCast_pow_eq_zero_of_le (n + 2) le_rfl) (family n) (columnProbe n u xs)
          (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hq) c hz
        simpa only [Nat.cast_add, Nat.cast_ofNat] using h
      rw [selector_apply]
      simp only [hc, ite_self, Finset.sum_const_zero, add_zero]
    · change (columnCharacter n ((b, u) :: xs)) z = 0
      simp only [columnCharacter, if_neg hlen, LinearMap.zero_apply]

theorem columnCharacter_period (n : ℕ) (a : Old n) (xs : List (Old n))
    (ha : a ∈ xs) (z : RootPresentation.Free (Fin 3) (width n)) :
    (n + 2 : ℤ) ^ CompressedPresentation.rootExponent a.1 • columnCharacter n xs z = 0 := by
  cases xs with
  | nil => simp at ha
  | cons j xs =>
    rcases j with ⟨b, u⟩
    by_cases hlen : xs.length = n
    · rw [columnCharacter_cons_apply n b u xs hlen]
      simp only [zsmul_eq_mul,
        Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      rcases a with ⟨a, i⟩
      cases a with
      | none =>
        exact selector_annihilated (blocks ((b, u) :: xs : List (Old n)))
          ((n + 2 : Value n) ^ (3 * width n + 1))
          (fun c => RootPresentation.freeCharacter (n + 2 : Value n) (columnProbe n u xs) c z)
          (fun c => RootPresentation.freeCharacter_generator_period (κ := width n)
            (n + 2 : Value n) (base_power_zero n) (columnProbe n u xs) c z)
      | some r =>
        have hr : r ∈ blocks ((b, u) :: xs : List (Old n)) := by
          rw [blocks, Multiset.mem_filterMap]
          exact ⟨(some r, i), ha, rfl⟩
        exact selector_column_period (n + 2 : Value n)
          (blocks ((b, u) :: xs : List (Old n))) r hr
          (fun c => RootPresentation.freeCharacter (n + 2 : Value n) (columnProbe n u xs) c z)
          (fun c => RootPresentation.freeCharacter_column_period (κ := width n) (n + 2 : Value n)
            (base_power_zero n) (columnProbe n u xs) c z)
    · simp only [columnCharacter, if_neg hlen, LinearMap.zero_apply, smul_zero]

end

end DimTor.Lie.pTor.Detector
