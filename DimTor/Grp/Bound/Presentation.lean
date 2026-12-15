import DimTor.Grp.Bound.Relations
import DimTor.Grp.Bound.Smith

/-!
# A free presentation adapted to the abelianization

Lift a Smith basis of the free abelian module presenting the abelianization.
To keep a surjection onto the original group, also include the original
generators corrected by words in the new lifts. The extra generators lie
in the commutator subgroup and have abelian order one. This avoids passing
to a nilpotent quotient merely to lift generators.
-/

namespace DimTor.Grp.Bound

noncomputable section

open Module

variable {G X : Type*} [Group G]

private def ab (x : G) : Additive (Abelianization G) := Additive.ofMul (Abelianization.of x)

@[simp] private theorem ab_one : ab (1 : G) = 0 := by simp [ab]

@[simp] private theorem ab_mul (x y : G) : ab (x * y) = ab x + ab y := by simp [ab]

@[simp] private theorem ab_inv (x : G) : ab x⁻¹ = -ab x := by simp [ab]

private theorem ab_pow (x : G) (n : ℕ) : ab (x ^ n) = n • ab x := by simp [ab]

private theorem ab_zpow (x : G) (n : ℤ) : ab (x ^ n) = n • ab x := by simp [ab]

private theorem central_of_ab {x : G} (h : ab x = 0) : x ∈ lowerCentralSeries G 1 := by
  rw [lowerCentralSeries_one, ← Abelianization.ker_of]
  exact h

private theorem ab_surj : Function.Surjective (ab (G := G)) := by
  intro x
  exact QuotientGroup.mk'_surjective (commutator G) x.toMul

private theorem exists_lift_ab (q : (X →₀ ℤ) →ₗ[ℤ] Additive (Abelianization G))
    (b : Basis X ℤ (X →₀ ℤ)) (y : X → G) (hy : ∀ i, ab (y i) = q (b i)) (v : X →₀ ℤ) :
    ∃ w : FreeGroup X, ab (FreeGroup.lift y w) = q v := by
  have hv : v ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact ⟨FreeGroup.of i, by rw [FreeGroup.lift_apply_of, hy]⟩
  | zero => exact ⟨1, by rw [map_one, ab_one, map_zero]⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨u, hu⟩ := hv
    obtain ⟨u', hu'⟩ := hv'
    exact ⟨u * u', by rw [map_mul, ab_mul, hu, hu', map_add]⟩
  | smul r v _ hv =>
    obtain ⟨u, hu⟩ := hv
    exact ⟨u ^ r, by rw [map_zpow, ab_zpow, hu, map_smul]⟩

private theorem corrected_surj (π₀ : FreeGroup X →* G) (hs : Function.Surjective π₀)
    (y a : X → G) (w : X → FreeGroup X)
    (ha : ∀ i, a i * FreeGroup.lift y (w i) = π₀ (FreeGroup.of i)) :
    Function.Surjective (FreeGroup.lift (Sum.elim y a)) := by
  let π := FreeGroup.lift (Sum.elim y a)
  have hy : (FreeGroup.lift y).range ≤ π.range := by
    apply FreeGroup.range_lift_le
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of (Sum.inl i), by simp [π]⟩
  have hg (i : X) : π₀ (FreeGroup.of i) ∈ π.range := by
    rw [← ha]
    exact π.range.mul_mem ⟨FreeGroup.of (Sum.inr i), by simp [π]⟩
      (hy ⟨w i, rfl⟩)
  intro x
  obtain ⟨g, rfl⟩ := hs x
  change π₀ g ∈ π.range
  induction g with
  | C1 => rw [map_one]; exact π.range.one_mem
  | of i => exact hg i
  | inv_of i hi => rw [map_inv]; exact π.range.inv_mem hi
  | mul g h hg' hh => rw [map_mul]; exact π.range.mul_mem hg' hh

private def vector (b : Basis X ℤ (X →₀ ℤ)) : FreeGroup (X ⊕ X) → (X →₀ ℤ) :=
  additiveWord (Sum.elim b (fun _ => 0))

private def orders (c : X → ℕ) := Sum.elim c (fun _ : X => 1)

private theorem ab_vector (q : (X →₀ ℤ) →ₗ[ℤ] Additive (Abelianization G))
    (b : Basis X ℤ (X →₀ ℤ)) (y a : X → G)
    (hy : ∀ i, ab (y i) = q (b i)) (ha : ∀ i, ab (a i) = 0) (g : FreeGroup (X ⊕ X)) :
    ab (FreeGroup.lift (Sum.elim y a) g) = q (vector b g) := by
  unfold vector
  induction g with
  | C1 => rw [map_one, ab_one, additiveWord_one, map_zero]
  | of i => cases i <;> simp only [FreeGroup.lift_apply_of, additiveWord_of,
      Sum.elim_inl, Sum.elim_inr, hy, ha, map_zero]
  | inv_of i hi => rw [map_inv, ab_inv, additiveWord_inv, map_neg, hi]
  | mul g h hg hh => rw [map_mul, ab_mul, additiveWord_mul, map_add, hg, hh]

private theorem projected_vector (b : Basis X ℤ (X →₀ ℤ)) (c : X → ℕ) {k : ℕ} (hk : k ≠ 1)
    (g : FreeGroup (X ⊕ X)) :
    linearPart (retain (orders c) k g) = b.constr ℤ
      (fun i => linearPart (retain (orders c) k (FreeGroup.of (Sum.inl i)))) (vector b g) := by
  unfold vector
  induction g with
  | C1 => rw [map_one, linearPart_one, additiveWord_one, map_zero]
  | of i =>
    cases i with
    | inl i => rw [additiveWord_of, Sum.elim_inl, Basis.constr_basis]
    | inr i =>
      rw [additiveWord_of, Sum.elim_inr, map_zero, retain_of]
      simp only [orders, Sum.elim_inr, Nat.dvd_one, if_neg hk, linearPart_one]
  | inv_of i hi => rw [map_inv, linearPart_inv, additiveWord_inv, map_neg, hi]
  | mul g h hg hh => rw [map_mul, linearPart_mul, additiveWord_mul, map_add, hg, hh]

/-- Every surjection from a finite-rank free group admits an adapted
presentation (on two copies of its alphabet). -/
theorem presentation_exists [Finite X] (π₀ : FreeGroup X →* G) (hs : Function.Surjective π₀) :
    Nonempty (Presentation (X ⊕ X) G) := by
  let q := Finsupp.linearCombination ℤ (fun i => ab (π₀ (FreeGroup.of i)))
  obtain ⟨b, c, hpow, hdiv⟩ := smith_coordinates q
  choose y hy using fun i => ab_surj (q (b i))
  have lift_old (i : X) : ∃ w : FreeGroup X,
      ab (FreeGroup.lift y w) = ab (π₀ (FreeGroup.of i)) := by
    obtain ⟨w, hw⟩ := exists_lift_ab q b y hy (Finsupp.single i 1)
    exact ⟨w, hw.trans (by simp [q])⟩
  choose w hw using lift_old
  let a := fun i => π₀ (FreeGroup.of i) * (FreeGroup.lift y (w i))⁻¹
  have ha (i : X) : ab (a i) = 0 := by unfold a; rw [ab_mul, ab_inv, hw, add_neg_cancel]
  let π := FreeGroup.lift (Sum.elim y a)
  refine ⟨⟨π, corrected_surj π₀ hs y a w (by intro i; exact inv_mul_cancel_right _ _),
    orders c, ?_, ?_⟩⟩
  · intro j
    apply central_of_ab
    rw [ab_pow]
    cases j with
    | inl i => simpa only [π, orders, FreeGroup.lift_apply_of, Sum.elim_inl, hy] using hpow i
    | inr i => simp only [π, FreeGroup.lift_apply_of, Sum.elim_inr, ha, smul_zero]
  · intro k u v huv
    by_cases hk : k = 1
    · subst k
      exact ⟨_, (one_smul ℕ _).symm⟩
    have hz : q (vector b u - vector b v) = 0 := by
      rw [map_sub, ← ab_vector q b y a hy ha, ← ab_vector q b y a hy ha]
      exact sub_eq_zero.mpr (congrArg ab huv)
    rw [projected_vector b c hk, projected_vector b c hk, ← map_sub]
    apply smith_multiple b c k _ _ _ (hdiv _ hz)
    intro i hi
    rw [Basis.constr_basis, retain_of, orders, Sum.elim_inl, if_neg hi, linearPart_one]

end

end DimTor.Grp.Bound
