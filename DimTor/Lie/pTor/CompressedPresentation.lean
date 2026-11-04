import DimTor.Lie.pTor.RootPresentation
import DimTor.Lie.pTor.FilteredWords

/-!
# The compressed Lie presentation

Each generator of the additive root group is represented by `[v₀,vⱼ]`.
The root relations identify the prescribed multiples of old generators
with these brackets. The quotient also imposes `γ_(p+2) = 0`.
-/

namespace DimTor.Lie.pTor.CompressedPresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {κ : ℕ}

abbrev Old (X : Type u) (κ : ℕ) := Option (Fin κ) × X

abbrev Generator (X : Type u) (κ : ℕ) :=
  Old X κ ⊕ Option (RootPresentation.Generator X κ)

abbrev Free (X : Type u) (κ : ℕ) := FreeLieAlgebra ℤ (Generator X κ)

def old (j : Old X κ) : Free X κ := FreeLieAlgebra.of ℤ (.inl j)

def auxiliary (j : Option (RootPresentation.Generator X κ)) : Free X κ :=
  FreeLieAlgebra.of ℤ (.inr j)

def marked (j : RootPresentation.Generator X κ) : Free X κ :=
  ⁅(auxiliary none : Free X κ), auxiliary (some j)⁆

def markedLinear : RootPresentation.Free X κ →ₗ[ℤ] Free X κ :=
  Finsupp.linearCombination ℤ marked

omit [Fintype X] [DecidableEq X] in
@[simp]
theorem markedLinear_alpha (b : Option (Fin κ)) (i : X) :
    markedLinear (RootPresentation.alpha b i) = marked (.inl (b, i)) := by
  simp [markedLinear, RootPresentation.alpha]

omit [Fintype X] [DecidableEq X] in
@[simp]
theorem markedLinear_rho (r : Fin κ) (i : X) :
    markedLinear (RootPresentation.rho r i) = marked (.inr (r, i)) := by
  simp [markedLinear, RootPresentation.rho]

def rootExponent : Option (Fin κ) → ℕ
  | none => 3 * κ + 1
  | some r => 3 * κ + 1 - 2 * RootTable.depth r

def rootRelation (p : ℕ) (j : Old X κ) : Free X κ :=
  (p : ℤ) ^ rootExponent j.1 • old j - marked (.inl j)

def ideal (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) : LieIdeal ℤ (Free X κ) :=
  LieSubmodule.lieSpan ℤ (Free X κ)
    (Set.range (rootRelation (X := X) (κ := κ) p) ∪
      markedLinear '' (RootPresentation.relations p C : Set (RootPresentation.Free X κ))) ⊔
    LieModule.lowerCentralSeries ℤ (Free X κ) (Free X κ) (p + 1)

abbrev Ring (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) := Free X κ ⧸ ideal p C

def quotientMap (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) :
    Free X κ →ₗ⁅ℤ⁆ Ring p C :=
  { (ideal p C).toSubmodule.mkQ with map_lie' := by intros; rfl }

theorem quotientMap_eq_zero (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) (x : Free X κ) :
    quotientMap p C x = 0 ↔ x ∈ ideal p C :=
  LieSubmodule.Quotient.mk_eq_zero'

theorem quotientMap_surjective (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) :
    Function.Surjective (quotientMap p C) :=
  Submodule.mkQ_surjective _

theorem root_relation (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) (j : Old X κ) :
    (p : ℤ) ^ rootExponent j.1 • quotientMap p C (old j) =
      quotientMap p C (marked (.inl j)) := by
  have hm : rootRelation p j ∈ ideal p C := by
    apply (show LieSubmodule.lieSpan ℤ (Free X κ) _ ≤ ideal p C from le_sup_left)
    exact LieSubmodule.subset_lieSpan (Or.inl ⟨j, rfl⟩)
  have h := (quotientMap_eq_zero p C _).mpr hm
  simpa only [rootRelation, map_sub, map_smul, sub_eq_zero] using h

theorem marked_relation (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X)
    (x : RootPresentation.Free X κ) (hx : x ∈ RootPresentation.relations p C) :
    quotientMap p C (markedLinear x) = 0 := by
  apply (quotientMap_eq_zero p C _).mpr
  apply (show LieSubmodule.lieSpan ℤ (Free X κ) _ ≤ ideal p C from le_sup_left)
  exact LieSubmodule.subset_lieSpan (Or.inr ⟨x, hx, rfl⟩)

/-- The additive root group maps into the presented Lie ring. -/
def markedMap (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) :
    RootPresentation.Group p C →ₗ[ℤ] Ring p C :=
  (RootPresentation.relations p C).liftQ
    ((quotientMap p C).toLinearMap.comp markedLinear)
    (fun x hx => marked_relation p C x hx)

@[simp]
theorem markedMap_mk (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X)
    (x : RootPresentation.Free X κ) :
    markedMap p C ((RootPresentation.relations p C).mkQ x) =
      quotientMap p C (markedLinear x) := rfl

theorem marked_mem_lowerCentralSeries (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X)
    (j : RootPresentation.Generator X κ) :
    quotientMap p C (marked j) ∈ LieModule.lowerCentralSeries ℤ (Ring p C) (Ring p C) 1 := by
  rw [marked, LieHom.map_lie]
  exact lie_mem_lowerCentralSeries (m := 0) (n := 0) (by trivial) (by trivial)

theorem lowerCentralSeries_eq_bot (p : ℕ) (C : Option (Fin κ) → Seed.WedgePair X) :
    LieModule.lowerCentralSeries ℤ (Ring p C) (Ring p C) (p + 1) = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq (p + 1) (quotientMap_surjective p C)]
  apply le_antisymm _ bot_le
  rw [LieIdeal.map_le]
  rintro _ ⟨x, hx, rfl⟩
  change quotientMap p C x = 0
  exact (quotientMap_eq_zero p C x).mpr
    ((show LieModule.lowerCentralSeries ℤ (Free X κ) (Free X κ) (p + 1) ≤
      ideal p C from le_sup_right) hx)

end

end DimTor.Lie.pTor.CompressedPresentation
