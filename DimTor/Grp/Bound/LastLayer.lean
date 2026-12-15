import DimTor.Grp.Bound.Evaluation
import DimTor.Grp.Bound.Descent

/-!
# The difference of the two substitutions in top degree

The unknown rational coefficients in degree `d` of the exponential cancel.
What remains is a difference of values of the integral word on linear parts.
-/

namespace DimTor.Grp.Bound

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MonoidAlgebra (of)

variable {G X ι : Type*} [Group G] {d m : ℕ}

private theorem lower_of_last {g : G} (h : rho G (d + 1) g - 1 ∈ pos G (d + 1) ^ d) :
    rho G d g = 1 := by
  let q := red G (d + 1)
  have he : pos G (d + 1) ^ d =
      (augmentationIdeal ℚ G ^ d).map q.toRingHom :=
    (ideal_map_pow_of_surjective q.toRingHom Ideal.Quotient.mk_surjective _ d).symm
  rw [he] at h
  obtain ⟨x, hx, hq⟩ :=
    (Ideal.mem_map_iff_of_surjective q.toRingHom Ideal.Quotient.mk_surjective).mp h
  have hc : red G (d + 1) (of ℚ G g - 1) = red G (d + 1) x := by
    rw [map_sub, red_of, map_one]
    exact hq.symm
  have ht := (augmentationIdeal ℚ G).pow_le_pow_right (Nat.le_succ d) ((red_eq _ _).mp hc)
  rw [← red_of, ← map_one (red G d)]
  apply (red_eq G d).mpr
  simpa only [sub_add_cancel] using (augmentationIdeal ℚ G ^ d).add_mem ht hx

private theorem top_difference {a b : G}
    (h : rho G (d + 1) a - rho G (d + 1) b ∈ pos G (d + 1) ^ d) (v : G) :
    rho G (d + 1) (a * b⁻¹ * v) - 1 =
      (rho G (d + 1) a - rho G (d + 1) b) - (1 - rho G (d + 1) v) := by
  let R := rho G (d + 1)
  have hr : R (b⁻¹ * v) - 1 ∈ pos G (d + 1) ^ 1 := by
    rw [Submodule.pow_one]
    exact rho_sub_one _ _ _
  have hm := ideal_mul_pow h hr
  rw [pos_pow, Submodule.mem_bot, mul_sub, mul_one, sub_eq_zero, sub_mul, ← map_mul,
    ← map_mul, mul_inv_cancel_left, ← mul_assoc] at hm
  rw [← hm]
  abel

variable {U V : ι → FreeGroup X} {w : FreeGroup X} {W : FreeGroup ι}

/-- The element whose image in the presented group is the desired power. -/
def combined (w : FreeGroup X) (m : ℕ) (U V : ι → FreeGroup X) (W : FreeGroup ι) :=
  w ^ m * (FreeGroup.lift U W)⁻¹ * FreeGroup.lift V W

theorem lift_comp (π : FreeGroup X →* G) (U : ι → FreeGroup X) (W : FreeGroup ι) :
    π (FreeGroup.lift U W) = FreeGroup.lift (fun i => π (U i)) W := by
  have h : π.comp (FreeGroup.lift U) = FreeGroup.lift (fun i => π (U i)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h W

theorem combined_image (π : FreeGroup X →* G) (h : ∀ i, π (U i) = π (V i)) :
    π (combined w m U V W) = π w ^ m := by
  rw [combined, map_mul, map_mul, map_inv, map_pow, lift_comp, lift_comp, funext h,
    inv_mul_cancel_right]

variable [Fintype ι] {z : ι → ℤ}

private theorem last_formula
    (hw : w ∈ lowerCentralSeries (FreeGroup X) 1)
    (hu : Relation (d + 1) z U w) (hv : Relation (d + 1) z V 1)
    (hW : series (d + 1) m z FreeGroup.of - of ℚ _ W ∈ augmentationIdeal ℚ (FreeGroup ι) ^ d) :
    rho _ d (combined w m U V W) = 1 ∧
    rho _ (d + 1) (combined w m U V W) - 1 =
      linearWord (d + 1) V W - linearWord (d + 1) U W := by
  obtain ⟨hu₁, hu₂⟩ := hu.compare hw hW
  obtain ⟨hv₁, hv₂⟩ := hv.compare (Subgroup.one_mem _) hW
  rw [one_pow, map_one] at hv₁ hv₂
  have he := top_difference (a := w ^ m) (b := FreeGroup.lift U W) hu₁ (FreeGroup.lift V W)
  change rho _ (d + 1) (combined w m U V W) - 1 =
    (rho _ (d + 1) (w ^ m) - fullWord (d + 1) U W) - (1 - fullWord (d + 1) V W) at he
  constructor
  · apply lower_of_last
    rw [he]
    exact Submodule.sub_mem _ hu₁ hv₁
  · rw [he, hu₂, hv₂]
    abel

theorem combined_last {c : X → ℕ}
    (hw : w ∈ lowerCentralSeries (FreeGroup X) 1)
    (hu : Relation (d + 1) z U w) (hv : Relation (d + 1) z V 1)
    (hW : series (d + 1) m z FreeGroup.of - of ℚ _ W ∈ augmentationIdeal ℚ (FreeGroup ι) ^ d)
    (hc : ∀ k i, ∃ t,
      linearPart (retain c k (V i)) - linearPart (retain c k (U i)) = k • t) :
    LastLayer c d (combined w m U V W) := by
  refine ⟨(last_formula hw hu hv hW).1, ?_⟩
  intro k
  let r := retain c k
  have hw' : r w ∈ lowerCentralSeries (FreeGroup X) 1 :=
    lowerCentralSeries.map r 1 (Subgroup.mem_map_of_mem r hw)
  have hv' := hv.map r
  rw [map_one] at hv'
  have he := (last_formula hw' (hu.map r) hv' hW).2
  have hr : r (combined w m U V W) =
      combined (r w) m (fun i => r (U i)) (fun i => r (V i)) W := by
    unfold combined
    rw [map_mul, map_mul, map_pow, map_inv, lift_comp, lift_comp]
  rw [hr, he]
  exact linearWord_congr _ _ _ _ (hc k) _

/-- Apply the log-word construction to a matching pair of signed families. -/
theorem power_of_relations {s : ℕ} (π : FreeGroup X →* G) [Finite X] (c : X → ℕ)
    (hc : ∀ i, π (FreeGroup.of i) ^ c i ∈ lowerCentralSeries G 1)
    (hl : ∀ k u v, π u = π v → ∃ t,
      linearPart (retain c k u) - linearPart (retain c k v) = k • t)
    (hw : w ∈ lowerCentralSeries (FreeGroup X) 1)
    (hu : Relation (s + 2) z U w) (hv : Relation (s + 2) z V 1)
    (hπ : ∀ i, π (U i) = π (V i)) :
    π w ^ bound s ∈ lowerCentralSeries G (s + 1) := by
  obtain ⟨W, hW⟩ := exists_log_word s z
  have he := combined_last hw hu hv hW (c := c) (fun k i => hl k _ _ (hπ i).symm)
  have h := he.descend π hc
  rwa [combined_image π hπ] at h

end

end DimTor.Grp.Bound
