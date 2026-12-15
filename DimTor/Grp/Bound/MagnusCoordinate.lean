import DimTor.Grp.Bound.Collection
import DimTor.Grp.Bound.Coordinate

/-!
# Recovering a collected exponent by an integral Magnus coefficient

Only the forward estimate for the lower central series and the formula for
the leading term of a bracket word are needed from the Magnus representation.
-/

namespace DimTor.Grp.Bound

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor TruncatedAlgebra
open MonoidAlgebra (of lift)

variable {X Y : Type*}

private def homogeneous (X : Type*) (w : ℕ) :
    TruncatedAlgebra.Ring ℤ X w →ₗ[ℤ] TensorWords X :=
  ((degreeIdeal ℤ X (w + 1)).restrictScalars ℤ).liftQ
    (Finsupp.filterAddHom (fun v : FreeMonoid X => v.toList.length = w)).toIntLinearMap
    (by
      intro P hP
      apply (Finsupp.filter_eq_zero_iff _ _).mpr
      intro v hv
      exact DimTor.Lie.nTor.WordLength.coefficient_zero hP v (by omega))

private theorem homogeneous_tree (w : ℕ) (t : FreeMagma X) (ht : t.length = w) :
    homogeneous X w (quotientMap ℤ X w (DimTor.Lie.pTor.Dynkin.expand t)) =
      DimTor.Lie.pTor.Dynkin.expand t := by
  apply (Finsupp.filter_eq_self_iff _ _).mpr
  intro v hv
  have h := DimTor.Lie.pTor.Dynkin.multiset_of_mem_expand_support (R := ℤ) t v
    (Finsupp.mem_support_iff.mpr hv)
  exact (congrArg Multiset.card h).trans
    ((DimTor.Lie.pTor.Dynkin.card_weight_singleton _).trans ht)

private theorem homogeneous_one {w : ℕ} (hw : 0 < w) :
    homogeneous X w 1 = 0 := by
  rw [← map_one (quotientMap ℤ X w), MonoidAlgebra.one_def]
  exact Finsupp.filter_single_of_neg (fun v : FreeMonoid X => v.toList.length = w)
    (a := 1) (by simp [hw.ne])

namespace Family

variable (B : Family X Y) (a : Y)

private def detect : TruncatedAlgebra.Ring ℤ X (B.weight a) →ₗ[ℤ] ℤ :=
  (Finsupp.lapply (FreeMonoid.of a)).comp (B.read.comp (homogeneous X (B.weight a)))

private theorem detect_apply (x : TruncatedAlgebra.Ring ℤ X (B.weight a)) :
    B.detect a x = (B.read (homogeneous X (B.weight a) x)) (FreeMonoid.of a) := rfl

private theorem detect_one : B.detect a 1 = 0 := by
  rw [detect_apply, homogeneous_one (B.weight_pos a), map_zero]
  rfl

/-- Read the letter `a` after passing to its homogeneous degree. -/
def coord : Coordinate (FreeGroup X) (B.weight a) where
  eval := (B.detect a).comp (lift ℤ _ _ (Magnus.valueMap ℤ X (B.weight a))).toLinearMap
  one := by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, B.detect_one]
  vanish := by
    intro P hP
    have h := lift_mem (positiveIdeal ℤ X (B.weight a)) _
      (Magnus.valueMap_sub_one_mem ℤ X (B.weight a)) hP
    rw [positiveIdeal_pow_eq_bot, Submodule.mem_bot] at h
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, map_zero]

private theorem coord_equal_weight (b : Y) (hb : B.weight b = B.weight a) :
    (B.coord a).val (B.word b) = (DimTor.Lie.pTor.WordCharacters.generator b :
      TensorWords Y) (FreeMonoid.of a) := by
  have he : (B.coord a).val (B.word b) =
      B.detect a (Magnus.valueMap ℤ X (B.weight a) (B.word b)) := by
    rw [Coordinate.val, coord, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      MonoidAlgebra.lift_of]
  rw [he, word, sub_eq_iff_eq_add.mp (Magnus.top_word ℤ X _ (B.tree b) hb),
    map_add, detect_one, add_zero, detect_apply,
    homogeneous_tree _ _ hb, B.read_tree]

theorem coord_self : (B.coord a).val (B.word a) = 1 := by
  rw [coord_equal_weight _ _ _ rfl]
  exact Finsupp.single_eq_same

theorem coord_other {b : Y} (hb : b ≠ a) (hw : B.weight a ≤ B.weight b) :
    (B.coord a).val (B.word b) = 0 := by
  rcases hw.eq_or_lt with he | h
  · rw [coord_equal_weight _ _ _ he.symm]
    exact Finsupp.single_eq_of_ne (fun h => hb (FreeMonoid.of_injective h.symm))
  · exact (B.coord a).val_central (lowerCentralSeries_antitone
      (show B.weight a ≤ B.weight b - 1 by omega) (B.word_central b))

/-- The selected letter has minimum weight among the active letters. -/
structure Pick (d : ℕ) : Prop where
  small : B.weight a ≤ d
  first : ∀ b, B.weight a ≤ B.weight b

namespace Pick

variable {B a} {d : ℕ} (h : B.Pick a d)
include h

theorem central : B.subgroup d ≤ lowerCentralSeries (FreeGroup X) (B.weight a - 1) :=
  B.subgroup_central h.first (Nat.le_succ_of_le h.small)

theorem val_mul {g u : FreeGroup X} (hg : g ∈ B.subgroup d) (hu : u ∈ B.subgroup d) :
    (B.coord a).val (g * u) = (B.coord a).val g + (B.coord a).val u :=
  (B.coord a).val_mul (B.weight_pos _) (h.central hg) (h.central hu)

theorem val_zpow {g : FreeGroup X} (hg : g ∈ B.subgroup d) (k : ℤ) :
    (B.coord a).val (g ^ k) = k * (B.coord a).val g :=
  (B.coord a).val_zpow (B.weight_pos _) (h.central hg) k

theorem val_inv {g : FreeGroup X} (hg : g ∈ B.subgroup d) :
    (B.coord a).val g⁻¹ = -(B.coord a).val g := by
  simpa only [zpow_neg_one, neg_one_mul] using h.val_zpow hg (-1)

theorem val_rest {g : FreeGroup X} (hg : g ∈ (B.eliminate a d).subgroup d) :
    (B.coord a).val g = 0 := by
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨⟨⟨b, hb⟩, i⟩, rfl⟩ | hy
    · change (B.coord a).val (B.iterWord a b i) = 0
      cases i.val with
      | zero => exact B.coord_other a hb (h.first b)
      | succ i =>
        rw [iterWord_succ, commutatorElement_def]
        have hx := B.word_mem d a
        have hy' := B.iterWord_mem a d b i
        let H := B.subgroup d
        rw [h.val_mul (H.mul_mem (H.mul_mem hx hy') (H.inv_mem hx)) (H.inv_mem hy'),
          h.val_mul (H.mul_mem hx hy') (H.inv_mem hx), h.val_mul hx hy',
          h.val_inv hx, h.val_inv hy']
        abel
    · exact (B.coord a).val_central (lowerCentralSeries_antitone h.small hy)
  | one => exact Coordinate.val_one _
  | mul x y hx hy hx' hy' =>
    rw [h.val_mul (B.eliminate_le a d hx) (B.eliminate_le a d hy), hx', hy', zero_add]
  | inv x hx hx' => rw [h.val_inv (B.eliminate_le a d hx), hx', neg_zero]

/-- Projection to the subgroup on the remaining letters. -/
theorem remove {g : FreeGroup X} (hg : g ∈ B.subgroup d) :
    B.word a ^ (-(B.coord a).val g) * g ∈ (B.eliminate a d).subgroup d := by
  obtain ⟨k, b, hb, rfl⟩ := B.collect a d hg
  rw [h.val_mul ((B.subgroup d).zpow_mem (B.word_mem d a) k) (B.eliminate_le a d hb),
    h.val_zpow (B.word_mem d a), coord_self, h.val_rest hb, add_zero, mul_one, zpow_neg,
    inv_mul_cancel_left]
  exact hb

end Pick

end Family

end

end DimTor.Grp.Bound
