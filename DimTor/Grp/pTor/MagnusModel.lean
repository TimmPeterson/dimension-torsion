import DimTor.Grp.pTor.MagnusSubstitution

/-! # A nilpotent group with a faithful truncated Magnus representation

Taking the quotient by the representation kernel makes faithfulness immediate.
Functorial substitution descends all free-group automorphisms to this quotient.
-/

namespace DimTor.Grp.pTor.MagnusModel

noncomputable section

variable (R X : Type*) [CommRing R] (c : ℕ)

abbrev Group := FreeGroup X ⧸ (Magnus.freeMap R X c).ker

def quotientMap : FreeGroup X →* Group R X c := QuotientGroup.mk' _

theorem quotientMap_surjective : Function.Surjective (quotientMap R X c) :=
  QuotientGroup.mk'_surjective _

def representation : Group R X c →* (TruncatedAlgebra.Ring R X c)ˣ :=
  QuotientGroup.kerLift (Magnus.freeMap R X c)

theorem representation_injective : Function.Injective (representation R X c) :=
  QuotientGroup.kerLift_injective _

def valueMap : Group R X c →* TruncatedAlgebra.Ring R X c :=
  (Units.coeHom _).comp (representation R X c)

theorem valueMap_injective : Function.Injective (valueMap R X c) :=
  Units.val_injective.comp (representation_injective R X c)

@[simp]
theorem representation_quotientMap (g : FreeGroup X) :
    representation R X c (quotientMap R X c g) = Magnus.freeMap R X c g := rfl

@[simp]
theorem valueMap_quotientMap (g : FreeGroup X) :
    valueMap R X c (quotientMap R X c g) = Magnus.valueMap R X c g := rfl

theorem lowerCentralSeries_eq_bot : lowerCentralSeries (Group R X c) c = ⊥ := by
  rw [← lowerCentralSeries_map_eq (quotientMap R X c) (quotientMap_surjective R X c) c]
  apply le_antisymm _ bot_le
  rintro _ ⟨g, hg, rfl⟩
  exact (QuotientGroup.eq_one_iff g).mpr (Magnus.lowerCentralSeries_le_ker R X c hg)

def automorphism (e : MulAut (FreeGroup X)) : MulAut (Group R X c) :=
  QuotientGroup.congr _ _ e (Magnus.ker_map_automorphism R X c e)

@[simp]
theorem automorphism_quotientMap (e : MulAut (FreeGroup X)) (g : FreeGroup X) :
    automorphism R X c e (quotientMap R X c g) = quotientMap R X c (e g) := rfl

variable (Y : Type*)

def map (f : FreeGroup X →* FreeGroup Y) : Group R X c →* Group R Y c :=
  QuotientGroup.map _ _ f (Magnus.ker_le_comap R X Y c f)

@[simp]
theorem map_quotientMap (f : FreeGroup X →* FreeGroup Y) (g : FreeGroup X) :
    map R X c Y f (quotientMap R X c g) = quotientMap R Y c (f g) := rfl

theorem valueMap_map (f : FreeGroup X →* FreeGroup Y) (g : Group R X c) :
    valueMap R Y c (map R X c Y f g) =
      Magnus.substitution R X Y c f (valueMap R X c g) := by
  obtain ⟨g, rfl⟩ := quotientMap_surjective R X c g
  simpa only [map_quotientMap, valueMap_quotientMap] using
    (Magnus.valueMap_natural R X Y c f g).symm

end

end DimTor.Grp.pTor.MagnusModel
