import DimTor.Lie.pTor.Seed.Signed
import DimTor.Lie.pTor.RootPresentation

/-! # The root character supplied by the rank-three seed -/

namespace DimTor.Lie.pTor.Seed.RankThree

noncomputable section

open scoped BigOperators

abbrev width (n : ℕ) := Fintype.card (LowerIndex n)

/-- Index lower terms by their distinct successive depths. -/
def family (n : ℕ) : Option (Fin (width n)) → WedgePair (Fin 3)
  | none => top n
  | some r => lower n ((Fintype.equivFin (LowerIndex n)).symm r)

theorem family_context_degree (n : ℕ) (b : Option (Fin (width n))) :
    (family n b).context.sum (fun _ m => m) = n := by
  cases b with
  | none => exact top_context_degree n
  | some r => exact lower_context_degree n _

theorem family_left_ne_right (n : ℕ) (b : Option (Fin (width n))) :
    (family n b).left ≠ (family n b).right := by
  cases b with
  | none => exact top_left_ne_right n
  | some r => exact lower_left_ne_right n _

theorem family_trace (n : ℕ) :
    (family n none).trace - ∑ r : Fin (width n), (family n (some r)).trace =
      (n + 2 : ℤ) ^ 2 - 1 := by
  change (top n).trace - ∑ r, (lower n ((Fintype.equivFin (LowerIndex n)).symm r)).trace = _
  rw [(Fintype.equivFin (LowerIndex n)).symm.sum_comp (fun s => (lower n s).trace)]
  exact signed_trace n

theorem family_contract (n : ℕ) (g : Fin 3 →₀ ℕ)
    (hg : g.sum (fun _ m => m) = n) (u : Fin 3) :
    (family n none).contract u (MvPolynomial.monomial g 1) -
        ∑ r : Fin (width n), (family n (some r)).contract u (MvPolynomial.monomial g 1) =
      (n + 2 : ℤ) •
        (if g 1 = 0 then MvPolynomial.X u * MvPolynomial.monomial g 1 else 0) := by
  change (top n).contract u _ -
    ∑ r, (lower n ((Fintype.equivFin (LowerIndex n)).symm r)).contract u _ = _
  rw [(Fintype.equivFin (LowerIndex n)).symm.sum_comp
    (fun s => (lower n s).contract u (MvPolynomial.monomial g 1))]
  exact signed_contract n g hg u

theorem family_contract_coeff (n : ℕ) (g : Fin 3 →₀ ℕ)
    (hg : g.sum (fun _ m => m) = n) (u : Fin 3) (d : Fin 3 →₀ ℕ) :
    ∃ z : ℤ,
      (∑ i : Fin 3, ((family n none).row i).coeff d *
        (family n none).probe (bracketRow i u (MvPolynomial.monomial g 1))) -
      ∑ r : Fin (width n), ∑ i : Fin 3, ((family n (some r)).row i).coeff d *
        (family n (some r)).probe (bracketRow i u (MvPolynomial.monomial g 1)) = (n + 2 : ℤ) * z := by
  refine ⟨(if g 1 = 0 then MvPolynomial.X u * MvPolynomial.monomial g (1 : ℤ) else 0).coeff d, ?_⟩
  have h := congrArg (MvPolynomial.coeff d) (family_contract n g hg u)
  simpa only [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, WedgePair.coeff_contract,
    MvPolynomial.coeff_smul, smul_eq_mul] using h

theorem family_contract_coeff_cast {R : Type*} [CommRing R] (n : ℕ) (g : Fin 3 →₀ ℕ)
    (hg : g.sum (fun _ m => m) = n) (u : Fin 3) (d : Fin 3 →₀ ℕ) :
    ∃ z : R,
      (∑ i : Fin 3, (↑(((family n none).row i).coeff d) : R) *
        ↑((family n none).probe (bracketRow i u (MvPolynomial.monomial g 1)))) -
      ∑ r : Fin (width n), ∑ i : Fin 3, (↑(((family n (some r)).row i).coeff d) : R) *
        ↑((family n (some r)).probe (bracketRow i u (MvPolynomial.monomial g 1))) = (n + 2 : R) * z := by
  obtain ⟨z, hz⟩ := family_contract_coeff n g hg u d
  refine ⟨(z : R), ?_⟩
  simpa only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : R)) hz

/-- The explicit detecting character on the additive root group, for each
collapsed bracket column and each pattern of lower-block inputs. -/
def rootCharacter (n : ℕ) (g : Fin 3 →₀ ℕ) (hg : g.sum (fun _ m => m) = n)
    (u : Fin 3) (c : RootTable.Column (Fin (width n))) :
    RootPresentation.Group (n + 2) (family n) →ₗ[ℤ] ZMod ((n + 2) ^ (4 * width n + 2)) :=
  RootPresentation.character (n + 2)
    (ZMod.natCast_pow_eq_zero_of_le (n + 2) le_rfl) (family n)
    (fun i b => ((family n b).probe (bracketRow i u (MvPolynomial.monomial g 1)) : ℤ))
    (fun d => by simpa only [Nat.cast_add, Nat.cast_ofNat] using
      family_contract_coeff_cast n g hg u d) c

end

end DimTor.Lie.pTor.Seed.RankThree
