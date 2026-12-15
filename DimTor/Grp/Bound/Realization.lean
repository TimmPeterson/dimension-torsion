import DimTor.Grp.Bound.MagnusCoordinate
import DimTor.Grp.Bound.Denominators

/-!
# Realization of an integral group-like element by a word

Suppose a coordinate `c` of degree `w` is used to remove a letter `a` of weight
`w`. The pointwise projection `g ↦ a^(-c(g)) g` extends linearly to the group
algebra. On a group-like element `P` its value modulo the augmentation power
is just `a^(-c(P)) P`, since the first factor is an exponential of a filtered
function. Thus every elimination step preserves integrality and group-likeness.
-/

namespace DimTor.Grp.Bound

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MonoidAlgebra (of lift)

variable {G : Type*} [Group G] {N d w : ℕ} {P Q : MonoidAlgebra ℚ G}

private theorem induced_congr {H : Type*} [Group H] (f : G →* H) (h : red G N P = red G N Q) :
    red H N (induced ℚ f P) = red H N (induced ℚ f Q) := by
  rw [red_eq, ← map_sub]
  exact induced_mem f ((red_eq G N).mp h)

theorem GroupLike.congr (hP : GroupLike (d + 1) P) (h : red G (d + 1) P = red G (d + 1) Q) :
    GroupLike (d + 1) Q := by
  constructor
  · have hq : Q - P ∈ augmentationIdeal ℚ G ^ 1 :=
      (augmentationIdeal ℚ G).pow_le_pow_right (by omega) ((red_eq G (d + 1)).mp h.symm)
    rw [Submodule.pow_one] at hq
    simpa only [sub_add_sub_cancel] using (augmentationIdeal ℚ G).add_mem hq hP.aug
  · apply (red_eq (G × G) _).mp
    have e := (red_eq (G × G) _).mpr hP.diag
    rw [map_mul] at e ⊢
    rw [diagonal, left, right, ← induced_congr _ h, ← induced_congr _ h, ← induced_congr _ h]
    exact e

/-- Linear extension of a set map into the same group. -/
private def push (f : G → G) : MonoidAlgebra ℚ G →ₗ[ℚ] MonoidAlgebra ℚ G :=
  extend ℚ (fun g => of ℚ G (f g))

private theorem red_push (N : ℕ) (f : G → G) (P : MonoidAlgebra ℚ G) :
    red G N (push f P) = extend ℚ (fun g => rho G N (f g)) P := by
  induction P using MonoidAlgebra.induction_on with
  | hM a => rw [push, extend_of, extend_of, red_of]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | hsmul r x hx => rw [map_smul, map_smul, hx, map_smul]

private theorem project (hP : GroupLike N P) (c : Coordinate G w)
    (a : G) (ha : rho G N a - 1 ∈ pos G N ^ w) (k : ℤ) (hk : c.rat P = (k : ℚ)) :
    red G N (push (fun g => a ^ (-c.val g) * g) P) = red G N (of ℚ G (a ^ (-k)) * P) := by
  let L := logN N (rho G N a)
  let f : G → Cut G N := fun g => (c.val g : ℚ) • (-L)
  have hL : L ∈ pos G N := logN_mem (rho_sub_one G N a) _
  have hf : Filtered (pos G N) f := c.filtered ((pos G N ^ w).neg_mem (logN_mem ha _))
  have he (r : ℤ) : expN N ((r : ℚ) • (-L)) = rho G N (a ^ (-r)) := by
    rw [Int.cast_smul_eq_zsmul, smul_neg, ← neg_smul]
    have hm : (-r) • L ∈ pos G N := (pos G N).toAddSubgroup.zsmul_mem hL _
    rw [expN_eq (pow_zero_of_mem (pos_pow G N) hm)]
    exact exp_zsmul_map _ _ (nil_of_mem (pos_pow G N) hL)
      (exp_logN (pos_pow G N) (rho_sub_one G N a)) _
  have hp : (fun g => rho G N (a ^ (-c.val g) * g)) =
      (fun g => expN N (f g) * rho G N g) := by
    funext g
    rw [map_mul, ← he]
  rw [red_push, hp, hP.eval_mul (pos_pow G N) (hf.exp N) (rho_filtered G N),
    hP.eval_exp (pos_pow G N) hf, extend_rho, AlgHom.toLinearMap_apply,
    map_mul, red_of]
  unfold f
  rw [c.extend_mul, hk, he]

private def supported (H : Subgroup G) : Submodule ℚ (MonoidAlgebra ℚ G) :=
  Submodule.span ℚ (of ℚ G '' (H : Set G))

private theorem push_mem {H K : Subgroup G} {f : G → G} (hf : ∀ g ∈ H, f g ∈ K)
    (hp : P ∈ supported H) : push f P ∈ supported K := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [push, extend_of]
    exact Submodule.subset_span ⟨_, hf _ hg, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

private theorem red_last (hp : P ∈ supported (lowerCentralSeries G d)) :
    red G (d + 1) P = lift ℚ ℚ G 1 P • (1 : Cut G (d + 1)) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [red_of, rho_central_eq G hg, MonoidAlgebra.lift_of, MonoidHom.one_apply, one_smul]
  | zero => rw [map_zero, map_zero, zero_smul]
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, add_smul]
  | smul r x _ hx => rw [map_smul, hx, map_smul, smul_assoc]

/-- Every integral group-like element of a truncated rational free group ring
is the image of an actual group word. -/
theorem realize {X : Type*} [Finite X] {P : MonoidAlgebra ℚ (FreeGroup X)}
    (hp : GroupLike (d + 1) P) (hi : IntegralMod (d + 1) P) :
    ∃ W : FreeGroup X, red _ (d + 1) P = rho _ (d + 1) W := by
  let M := fun (Y : Type _) (B : Family X Y) =>
    ∀ p : MonoidAlgebra ℚ (FreeGroup X), GroupLike (d + 1) p → IntegralMod (d + 1) p →
      p ∈ supported (B.subgroup d) → ∃ W, red _ (d + 1) p = rho _ (d + 1) W
  suffices M X (Family.initial X) by
    apply this P hp hi
    rw [Family.initial_subgroup]
    clear hp hi
    induction P using MonoidAlgebra.induction_on with
    | hM a => exact Submodule.subset_span ⟨a, Subgroup.mem_top _, rfl⟩
    | hadd x y hx hy => exact Submodule.add_mem _ hx hy
    | hsmul r x hx => exact Submodule.smul_mem _ _ hx
  refine elimination_induction d M ?_ ?_ X (Family.initial X)
  · intro Y B h p hG _ hs
    rw [B.subgroup_last h] at hs
    have hε : lift ℚ ℚ (FreeGroup X) 1 (p - 1) = 0 := hG.aug
    rw [map_sub, map_one (lift ℚ ℚ (FreeGroup X) 1), sub_eq_zero] at hε
    exact ⟨1, by rw [red_last hs, hε, one_smul, map_one]⟩
  · intro Y B a ha hmin ih p hG hI hs
    have h : B.Pick a d := ⟨ha, hmin⟩
    obtain ⟨k, hk⟩ := (B.coord a).integral (Nat.lt_succ_of_le ha) hI
    let u := B.word a
    let f := fun g => u ^ (-(B.coord a).val g) * g
    have ha' : rho _ (d + 1) u - 1 ∈ pos (FreeGroup X) (d + 1) ^ B.weight a := by
      simpa only [Nat.sub_add_cancel (B.weight_pos a)] using
        rho_central (FreeGroup X) (d + 1) (B.word_central a)
    have he := project hG (B.coord a) u ha' k hk
    have hQ := (hG.mul_of (u ^ (-k))).congr he.symm
    have hIq : IntegralMod (d + 1) (push f p) := by
      obtain ⟨x, hx⟩ := (IntegralMod.basis (u ^ (-k))).mul hI
      exact ⟨x, he.trans hx⟩
    obtain ⟨W, hW⟩ := ih _ hQ hIq (push_mem (f := f) (fun _ hg => h.remove hg) hs)
    have ht := he.symm.trans hW
    refine ⟨u ^ k * W, ?_⟩
    rw [map_mul, red_of] at ht
    rw [map_mul, ← ht, ← mul_assoc, ← map_mul, zpow_neg, mul_inv_cancel, map_one, one_mul]

/-- Realization for the exponential in the exponent bound. Only degrees
through `s` must be integral, even if the series is computed further. -/
theorem exists_log_word {ι : Type*} [Fintype ι] (s : ℕ) (z : ι → ℤ) :
    ∃ W : FreeGroup ι, series (s + 2) (bound s) z FreeGroup.of - of ℚ _ W ∈
      augmentationIdeal ℚ (FreeGroup ι) ^ (s + 1) := by
  have hg := series_groupLike (s + 2) (bound s) z (FreeGroup.of (α := ι))
  have hg' : GroupLike (s + 1) (series (s + 2) (bound s) z FreeGroup.of) :=
    ⟨hg.aug, (augmentationIdeal ℚ _).pow_le_pow_right (by omega) hg.diag⟩
  obtain ⟨W, hW⟩ := realize hg' (series_integral _ _ _ _)
  exact ⟨W, (red_eq _ _).mp hW⟩

end

end DimTor.Grp.Bound
