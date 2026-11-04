import DimTor.Grp.pTor.Magnus

/-! # Substitution in the truncated Magnus algebra -/

namespace DimTor.Grp.pTor.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor WordCharacters TruncatedAlgebra

variable (R X Y : Type*) [CommRing R] (c : ℕ)

/-- Every assignment of generators to the positive ideal respects the truncation. -/
def algebraSubstitution (u : X → TruncatedAlgebra.Ring R Y c)
    (hu : ∀ x, u x ∈ positiveIdeal R Y c) :
    TruncatedAlgebra.Ring R X c →ₐ[R] TruncatedAlgebra.Ring R Y c :=
  Ideal.Quotient.liftₐ (degreeIdeal R X (c + 1)) (associativeEval u) (by
    intro P hP
    have h := associativeEval_mem_ideal_pow (positiveIdeal R Y c) u (fun _ => 1)
      (fun x => by simpa only [Submodule.pow_one] using hu x) P (c + 1) (by
        intro xs hxs
        simpa using (mem_lengthAtLeast (c + 1) P).mp hP xs hxs)
    rw [positiveIdeal_pow_eq_bot, Submodule.mem_bot] at h
    exact h)

@[simp]
theorem algebraSubstitution_generator (u : X → TruncatedAlgebra.Ring R Y c)
    (hu : ∀ x, u x ∈ positiveIdeal R Y c) (x : X) :
    algebraSubstitution R X Y c u hu (quotientMap R X c (generator x)) = u x := by
  change associativeEval u (generator x) = u x
  simp [generator]

/-- Substitute the Magnus images of arbitrary free-group words for the generators. -/
def substitution (f : FreeGroup X →* FreeGroup Y) :
    TruncatedAlgebra.Ring R X c →ₐ[R] TruncatedAlgebra.Ring R Y c :=
  algebraSubstitution R X Y c (fun x => valueMap R Y c (f (FreeGroup.of x)) - 1)
    (fun x => valueMap_sub_one_mem R Y c (f (FreeGroup.of x)))

theorem valueMap_natural (f : FreeGroup X →* FreeGroup Y) (g : FreeGroup X) :
    substitution R X Y c f (valueMap R X c g) = valueMap R Y c (f g) := by
  have he : (substitution R X Y c f).toMonoidHom.comp (valueMap R X c) =
      (valueMap R Y c).comp f := by
    ext x
    change substitution R X Y c f (valueMap R X c (FreeGroup.of x)) = _
    rw [valueMap_of, map_add, map_one]
    change 1 + algebraSubstitution R X Y c _ _ (quotientMap R X c (generator x)) = _
    rw [algebraSubstitution_generator]
    abel
  exact DFunLike.congr_fun he g

theorem ker_le_comap (f : FreeGroup X →* FreeGroup Y) :
    (freeMap R X c).ker ≤ (freeMap R Y c).ker.comap f := by
  intro g hg
  change freeMap R X c g = 1 at hg
  have hv : valueMap R X c g = 1 := by
    change (freeMap R X c g : TruncatedAlgebra.Ring R X c) = 1
    rw [hg]
    rfl
  apply Units.ext
  change valueMap R Y c (f g) = 1
  rw [← valueMap_natural, hv, map_one]

theorem ker_map_automorphism (e : MulAut (FreeGroup X)) :
    (freeMap R X c).ker.map e.toMonoidHom = (freeMap R X c).ker := by
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mpr (ker_le_comap R X X c e.toMonoidHom)
  · intro g hg
    exact ⟨e.symm g, ker_le_comap R X X c e.symm.toMonoidHom hg, e.apply_symm_apply g⟩

end

end DimTor.Grp.pTor.Magnus
