import DimTor.Grp.Naturality

/-! # The universal quotient of a prescribed nilpotency class -/

namespace DimTor.Grp.pTor.NilpotentQuotient

variable (G : Type*) [_root_.Group G] (c : ℕ)

abbrev Group := G ⧸ lowerCentralSeries G c

def quotientMap : G →* Group G c := QuotientGroup.mk' _

theorem quotientMap_surjective : Function.Surjective (quotientMap G c) :=
  QuotientGroup.mk'_surjective _

theorem lowerCentralSeries_eq_bot : lowerCentralSeries (Group G c) c = ⊥ := by
  rw [← lowerCentralSeries_map_eq (quotientMap G c) (quotientMap_surjective G c) c]
  exact QuotientGroup.map_mk'_self _

/-- Every automorphism preserves the characteristic lower central term. -/
def automorphism (e : MulAut G) : MulAut (Group G c) :=
  QuotientGroup.congr _ _ e (lowerCentralSeries_map_eq e.toMonoidHom e.surjective c)

@[simp]
theorem automorphism_quotientMap (e : MulAut G) (g : G) :
    automorphism G c e (quotientMap G c g) = quotientMap G c (e g) := rfl

end DimTor.Grp.pTor.NilpotentQuotient
