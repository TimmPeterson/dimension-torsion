import DimTor.Grp.pTor.TruncatedAlgebra

/-! # Homogeneous linear characters on the truncated word algebra -/

namespace DimTor.Grp.pTor.TruncatedAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters

variable {R X M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def degreePart (c : ℕ) : Algebra R X →ₗ[R] Algebra R X := by
  classical
  let S : Set (FreeMonoid X) := {xs | xs.toList.length = c}
  exact (Finsupp.supported R R S).subtype.comp (Finsupp.restrictDom R R S)

theorem degreePart_apply (c : ℕ) (P : Algebra R X) (xs : FreeMonoid X) :
    degreePart c P xs = if xs.toList.length = c then P xs else 0 := by
  classical
  exact Finsupp.filter_apply _ _ _

theorem degreePart_eq_self (c : ℕ) (P : Algebra R X)
    (hP : ∀ xs ∈ P.support, xs.toList.length = c) : degreePart c P = P := by
  classical
  ext xs
  rw [degreePart_apply]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp (fun hx => h (hP xs hx))).symm

theorem degreePart_eq_zero (c : ℕ) (P : Algebra R X)
    (hP : ∀ xs ∈ P.support, xs.toList.length ≠ c) : degreePart c P = 0 := by
  classical
  ext xs
  rw [degreePart_apply]
  split_ifs with h
  · exact Finsupp.notMem_support_iff.mp (fun hx => hP xs hx h)
  · rfl

theorem degreePart_expand (t : FreeMagma X) :
    degreePart t.length (Dynkin.expand (R := R) t) = Dynkin.expand t := by
  apply degreePart_eq_self
  intro xs hxs
  have h := congrArg Multiset.card (Dynkin.multiset_of_mem_expand_support t xs hxs)
  simpa only [Multiset.coe_card, Dynkin.card_weight_singleton] using h

theorem degreePart_expansion (c : ℕ) {z : FreeLieAlgebra R X}
    (hz : z ∈ Submodule.span R (Dynkin.eval (FreeLieAlgebra.of R) ''
      {t : FreeMagma X | t.length = c})) : degreePart c (expansion z) = expansion z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    change t.length = c at ht
    change degreePart c (FreeLieAlgebra.lift R generator (Dynkin.eval (FreeLieAlgebra.of R) t)) =
      FreeLieAlgebra.lift R generator (Dynkin.eval (FreeLieAlgebra.of R) t)
    simp only [Dynkin.lift_eval]
    exact ht ▸ degreePart_expand t
  | zero => simp
  | add z z' _ _ hz hz' => simp only [map_add, hz, hz']
  | smul r z _ hz => simp only [map_smul, hz]

theorem degreePart_eq_zero_of_degreeIdeal (c : ℕ) {P : Algebra R X}
    (hP : P ∈ degreeIdeal R X (c + 1)) : degreePart c P = 0 := by
  apply degreePart_eq_zero
  intro xs hxs
  have h := (mem_lengthAtLeast _ _).mp hP xs hxs
  omega

/-- Retaining degree `c` makes any linear functional descend through truncation at `c`. -/
def degreeCharacter (c : ℕ) (f : Algebra R X →ₗ[R] M) : Ring R X c →ₗ[R] M :=
  ((degreeIdeal R X (c + 1)).restrictScalars R).liftQ (f.comp (degreePart c)) (by
    intro P hP
    change f (degreePart c P) = 0
    rw [degreePart_eq_zero_of_degreeIdeal c hP, map_zero])

@[simp]
theorem degreeCharacter_quotientMap (c : ℕ) (f : Algebra R X →ₗ[R] M) (P : Algebra R X) :
    degreeCharacter c f (quotientMap R X c P) = f (degreePart c P) := rfl

theorem degreeCharacter_expansion (c : ℕ) (f : Algebra R X →ₗ[R] M)
    {z : FreeLieAlgebra R X} (hz : z ∈ Submodule.span R
      (Dynkin.eval (FreeLieAlgebra.of R) '' {t : FreeMagma X | t.length = c})) :
    degreeCharacter c f (quotientMap R X c (expansion z)) = f (expansion z) := by
  rw [degreeCharacter_quotientMap, degreePart_expansion c hz]

end

end DimTor.Grp.pTor.TruncatedAlgebra
