import DimTor.Grp.pTor.TruncatedAlgebra
import DimTor.Grp.pTor.NilpotentQuotient
import DimTor.Grp.pTor.LeadingTerm
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # The Magnus map on the free nilpotent group -/

namespace DimTor.Grp.pTor.Magnus

noncomputable section

open DimTor.Lie.pTor WordCharacters TruncatedAlgebra

variable (R X : Type*) [CommRing R] (c : ℕ)

def freeMap : FreeGroup X →* (TruncatedAlgebra.Ring R X c)ˣ :=
  FreeGroup.lift (generatorUnit R X c)

def valueMap : FreeGroup X →* TruncatedAlgebra.Ring R X c :=
  (Units.coeHom _).comp (freeMap R X c)

@[simp]
theorem valueMap_of (x : X) :
    valueMap R X c (FreeGroup.of x) = 1 + quotientMap R X c (generator x) := by
  simp [valueMap, freeMap]

theorem valueMap_sub_one_mem (g : FreeGroup X) :
    valueMap R X c g - 1 ∈ positiveIdeal R X c := by
  let K := ((Ideal.Quotient.mk (positiveIdeal R X c)).toMonoidHom.comp (valueMap R X c)).ker
  have htop : (⊤ : Subgroup (FreeGroup X)) ≤ K := by
    rw [← FreeGroup.closure_range_of]
    apply K.closure_le.mpr
    rintro _ ⟨x, rfl⟩
    change Ideal.Quotient.mk (positiveIdeal R X c) (valueMap R X c (FreeGroup.of x)) = 1
    rw [Ideal.Quotient.mk_eq_one_iff_sub_mem, valueMap_of, add_sub_cancel_left]
    exact Ideal.mem_map_of_mem (quotientMap R X c)
      (DimTor.Lie.nTor.WordLength.generator_mem x)
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (htop (Subgroup.mem_top g))

theorem lowerCentralSeries_le_ker : lowerCentralSeries (FreeGroup X) c ≤ (freeMap R X c).ker := by
  intro g hg
  have h := lowerCentralSeries_map_sub_one (valueMap R X c) (positiveIdeal R X c)
    (valueMap_sub_one_mem R X c) c hg
  rw [positiveIdeal_pow_eq_bot, Submodule.mem_bot] at h
  apply Units.ext
  exact sub_eq_zero.mp h

def nilpotentMap : NilpotentQuotient.Group (FreeGroup X) c →* (TruncatedAlgebra.Ring R X c)ˣ :=
  QuotientGroup.lift _ (freeMap R X c) (lowerCentralSeries_le_ker R X c)

@[simp]
theorem nilpotentMap_quotientMap (g : FreeGroup X) :
    nilpotentMap R X c (NilpotentQuotient.quotientMap _ c g) = freeMap R X c g := rfl

theorem map_expand (t : FreeMagma X) :
    quotientMap R X c (Dynkin.expand (R := R) t) =
      Dynkin.eval (fun x => quotientMap R X c (generator x)) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul s t hs ht =>
    change quotientMap R X c (Dynkin.expand s * Dynkin.expand t - Dynkin.expand t * Dynkin.expand s) =
      _ * _ - _ * _
    rw [map_sub, map_mul, map_mul, hs, ht]

/-- In the top degree there is no error term: a group word is its associative Lie expansion. -/
theorem top_word (t : FreeMagma X) (ht : t.length = c) :
    valueMap R X c (Words.eval FreeGroup.of t) - 1 =
      quotientMap R X c (Dynkin.expand (R := R) t) := by
  have h := map_word_sub_one_sub_lie_mem (valueMap R X c) (positiveIdeal R X c)
    (valueMap_sub_one_mem R X c) FreeGroup.of t
  rw [ht, positiveIdeal_pow_eq_bot, Submodule.mem_bot] at h
  have hg : (fun x : X => valueMap R X c (FreeGroup.of x) - 1) =
      (fun x => quotientMap R X c (generator x)) := by
    funext x
    rw [valueMap_of, add_sub_cancel_left]
  rw [hg, ← map_expand] at h
  exact sub_eq_zero.mp h

end

end DimTor.Grp.pTor.Magnus
