import DimTor.Grp.Bound.MagnusCoordinate
import DimTor.Grp.Bound.Periods
import DimTor.Grp.pTor.PowerLinearization

/-!
# Integral descent in the last degree

The projection `retain c k` keeps exactly the letters whose orders are divisible
by `k`. Testing divisibility after these projections replaces a decomposition
by multidegrees and a Bézout argument. For a collected bracket it suffices to
take `k` equal to its order in the target lower central factor.
-/

namespace DimTor.Grp.Bound

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MonoidAlgebra (of)

variable {G X Y : Type*} [Group G] {c : X → ℕ} {d : ℕ}

namespace Family

theorem retain_mem (B : Family X Y) (c : X → ℕ) (k d : ℕ) {g : FreeGroup X}
    (hg : g ∈ B.subgroup d) : retain c k g ∈ B.subgroup d := by
  suffices B.subgroup d ≤ (B.subgroup d).comap (retain c k) from this hg
  refine B.subgroup_le d (fun y => ?_) (fun x hx => ?_)
  · change retain c k (B.word y) ∈ B.subgroup d
    rcases retain_word c k (B.tree y) with h | h
    · exact h.symm ▸ (B.subgroup d).one_mem
    · exact h.symm ▸ B.word_mem d y
  · exact B.central_le d (lowerCentralSeries.map (retain c k) d (Subgroup.mem_map_of_mem _ hx))

/-- If a projection keeps the selected tree, its coordinate does not change. -/
theorem Pick.retain_val {B : Family X Y} {a : Y} (h : B.Pick a d) (k : ℕ)
    (ha : retain c k (B.word a) = B.word a) {g : FreeGroup X} (hg : g ∈ B.subgroup d) :
    (B.coord a).val (retain c k g) = (B.coord a).val g := by
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨b, rfl⟩ | hy
    · by_cases hb : b = a
      · rw [hb, ha]
      rcases retain_word c k (B.tree b) with h' | h'
      · change retain c k (B.word b) = 1 at h'
        rw [h', Coordinate.val_one, B.coord_other a hb (h.first b)]
      · exact congrArg (B.coord a).val h'
    · have h' := lowerCentralSeries.map (retain c k) d (Subgroup.mem_map_of_mem _ hy)
      rw [Coordinate.val_central _ (lowerCentralSeries_antitone h.small h'),
        Coordinate.val_central _ (lowerCentralSeries_antitone h.small hy)]
  | one => rw [map_one]
  | mul x y hx hy hx' hy' =>
    rw [map_mul, h.val_mul (B.retain_mem c k d hx) (B.retain_mem c k d hy),
      h.val_mul hx hy, hx', hy']
  | inv x hx hx' =>
    rw [map_inv, h.val_inv (B.retain_mem c k d hx), h.val_inv hx, hx']

end Family

/-- All information needed from the two substitutions at the last step. -/
structure LastLayer (c : X → ℕ) (d : ℕ) (g : FreeGroup X) : Prop where
  lower : rho _ d g = 1
  divisible : ∀ k : ℕ, ∃ y : MonoidAlgebra ℤ (FreeGroup X),
    rho _ (d + 1) (retain c k g) - 1 = k • toCut _ (d + 1) y

namespace LastLayer

variable {g u : FreeGroup X}

theorem mul (hg : LastLayer c d g) (hu : LastLayer c d u) : LastLayer c d (g * u) := by
  constructor
  · rw [map_mul, hg.lower, hu.lower, one_mul]
  intro k
  obtain ⟨x, hx⟩ := hg.divisible k
  obtain ⟨y, hy⟩ := hu.divisible k
  refine ⟨x * of ℤ _ (retain c k u) + y, ?_⟩
  rw [map_mul, map_mul, map_add, map_mul, toCut_of, smul_add, ← smul_mul_assoc, ← hx,
    ← hy, sub_mul, one_mul, sub_add_sub_cancel]

theorem power (hd : 0 < d) (hu : u ∈ lowerCentralSeries (FreeGroup X) (d - 1))
    (r : ℤ) (hr : ∀ k, retain c k u = u → (k : ℤ) ∣ r)
    (hw : ∀ k, retain c k u = 1 ∨ retain c k u = u) : LastLayer c d (u ^ r) := by
  constructor
  · have h := (lowerCentralSeries _ _).zpow_mem hu r
    have e := rho_central_eq (FreeGroup X) h
    rwa [Nat.sub_add_cancel hd] at e
  intro k
  rw [map_zpow]
  rcases hw k with h | h
  · exact ⟨0, by rw [h, one_zpow, map_one, sub_self, map_zero, smul_zero]⟩
  rw [h]
  obtain ⟨b, hb⟩ := hr k h
  let R := rho (FreeGroup X) (d + 1)
  let J := pos (FreeGroup X) (d + 1)
  have he : R u - 1 ∈ J ^ d := by
    simpa only [Nat.sub_add_cancel hd] using rho_central (FreeGroup X) (d + 1) hu
  have hsq : (R u - 1) * (R u - 1) = 0 := by
    have h' := J.pow_le_pow_right (show d + 1 ≤ d + d by omega) (ideal_mul_pow he he)
    rwa [show J ^ (d + 1) = ⊥ from pos_pow _ _, Submodule.mem_bot] at h'
  refine ⟨b • (of ℤ _ u - 1), ?_⟩
  rw [pTor.map_zpow_sub_one_of_square_zero R u hsq, hb, mul_smul, natCast_zsmul,
    map_zsmul, map_sub, toCut_of, map_one]

theorem coord_zero (hg : LastLayer c d g) {w : ℕ} (hw : w < d) (f : Coordinate (FreeGroup X) w) :
    f.val g = 0 := by
  have h : red _ d (of ℚ _ g) = red _ d 1 := by rw [red_of, hg.lower, map_one]
  have h' := f.congr hw h
  rw [Coordinate.rat_of, Coordinate.rat_one] at h'
  exact_mod_cast h'

theorem coord_dvd (hg : LastLayer c d g) {B : Family X Y} {a : Y}
    (h : B.Pick a d) (hmem : g ∈ B.subgroup d)
    (k : ℕ) (ha : retain c k (B.word a) = B.word a) :
    (k : ℤ) ∣ (B.coord a).val g := by
  obtain ⟨y, hy⟩ := hg.divisible k
  rw [← h.retain_val k ha hmem]
  exact (B.coord a).dvd (Nat.lt_succ_of_le h.small) hy

/-- Apply the selected coordinate, then pass to the remaining commutators. -/
theorem descend [Finite X] (π : FreeGroup X →* G)
    (hc : ∀ i, π (FreeGroup.of i) ^ c i ∈ lowerCentralSeries G 1)
    (hg : LastLayer c d g) : π g ∈ lowerCentralSeries G d := by
  let M := fun (Y : Type _) (B : Family X Y) =>
    ∀ x ∈ B.subgroup d, LastLayer c d x → π x ∈ lowerCentralSeries G d
  suffices M X (Family.initial X) by
    exact this g (by rw [Family.initial_subgroup]; exact Subgroup.mem_top _) hg
  refine elimination_induction d M ?_ ?_ X (Family.initial X)
  · intro Y B h x hx _
    rw [B.subgroup_last h] at hx
    exact lowerCentralSeries.map π d (Subgroup.mem_map_of_mem _ hx)
  · intro Y B a ha hmin ih x hx hl
    have h : B.Pick a d := ⟨ha, hmin⟩
    rcases ha.eq_or_lt with he | he
    · let r := (B.coord a).val x
      have hkeep : retain c (period d (π (B.word a))) (B.word a) = B.word a := by
        apply retain_of_dvd_period π c hc _ (B.tree a)
        change period d (π (B.word a)) ∣ period (B.weight a) (π (B.word a))
        rw [he]
      have hperiod : π (B.word a) ^ r ∈ lowerCentralSeries G d :=
        period_dvd_int.mp (hl.coord_dvd h hx _ hkeep)
      have hd : 0 < d := he ▸ B.weight_pos a
      have hu := B.word_central a
      rw [he] at hu
      have hp : LastLayer c d (B.word a ^ (-r)) :=
        power hd hu _ (fun k hk => dvd_neg.mpr (hl.coord_dvd h hx k hk))
          (fun k => retain_word c k (B.tree a))
      have ht := ih _ (h.remove hx) (hp.mul hl)
      rw [map_mul, map_zpow, zpow_neg] at ht
      change (π (B.word a) ^ r)⁻¹ * π x ∈ lowerCentralSeries G d at ht
      simpa only [mul_inv_cancel_left] using (lowerCentralSeries G d).mul_mem hperiod ht
    · have ht := h.remove hx
      rw [hl.coord_zero he, neg_zero, zpow_zero, one_mul] at ht
      exact ih x ht hl

end LastLayer

end

end DimTor.Grp.Bound
