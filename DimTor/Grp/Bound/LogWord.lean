import DimTor.Grp.Bound.Quotient

/-! # The group-like series associated with a signed family of group elements -/

namespace DimTor.Grp.Bound

noncomputable section

open MonoidAlgebra (of)

variable {G ι A : Type*} [Group G] [Fintype ι] [Ring A] [Algebra ℚ A]

/-- A linear combination of logarithms, scaled by a common denominator. -/
def logSum (N m : ℕ) (z : ι → ℤ) (f : ι → A) : A :=
  (m : ℚ) • ∑ i, (z i : ℚ) • logN N (f i)

/-- A polynomial representative of the exponential in the rational group ring. -/
def series (N m : ℕ) (z : ι → ℤ) (g : ι → G) : MonoidAlgebra ℚ G :=
  expN N (logSum N m z (fun i => of ℚ G (g i)))

theorem map_logSum {B : Type*} [Ring B] [Algebra ℚ B] {F : Type*}
    [FunLike F A B] [RingHomClass F A B] (φ : F) (N m : ℕ) (z : ι → ℤ) (f : ι → A) :
    φ (logSum N m z f) = logSum N m z (fun i => φ (f i)) := by
  simp only [logSum, map_rat_smul, map_sum, map_logN]

theorem logSum_mem {J : Ideal A} {f : ι → A} (hf : ∀ i, f i - 1 ∈ J)
    (N m : ℕ) (z : ι → ℤ) : logSum N m z f ∈ J :=
  ideal_smul (J.sum_mem fun i _ => ideal_smul (logN_mem (hf i) N) _) _

theorem map_series {F : Type*} [FunLike F (MonoidAlgebra ℚ G) A]
    [RingHomClass F (MonoidAlgebra ℚ G) A] (φ : F) {N : ℕ} {J : Ideal A} [J.IsTwoSided]
    (hJ : J ^ N = ⊥) (hφ : ∀ g, φ (of ℚ G g) - 1 ∈ J) (m : ℕ) (z : ι → ℤ) (g : ι → G) :
    φ (series N m z g) = IsNilpotent.exp (logSum N m z (fun i => φ (of ℚ G (g i)))) := by
  rw [series, map_expN, map_logSum,
    expN_eq (pow_zero_of_mem hJ (logSum_mem (fun i => hφ (g i)) N m z))]

theorem series_groupLike (N m : ℕ) (z : ι → ℤ) (g : ι → G) :
    GroupLike N (series N m z g) := by
  constructor
  · exact expN_sub_one_mem (logSum_mem
      (fun i => of_sub_one_mem_augmentationIdeal ℚ G (g i)) N m z) N
  let R := red (G × G) N
  let Δ := R.comp (diagonal G)
  let L := R.comp (left G G)
  let T := R.comp (right G G)
  let J := pos (G × G) N
  have hJ : J ^ N = ⊥ := pos_pow _ _
  have near (f : G →* G × G) (a : G) : (R.comp (induced ℚ f)) (of ℚ G a) - 1 ∈ J := by
    rw [AlgHom.comp_apply, induced_of]
    exact rho_sub_one _ _ _
  have nΔ : ∀ a, Δ (of ℚ G a) - 1 ∈ J := near _
  have nL : ∀ a, L (of ℚ G a) - 1 ∈ J := near _
  have nT : ∀ a, T (of ℚ G a) - 1 ∈ J := near _
  have hc (x y : MonoidAlgebra ℚ G) : Commute (L x) (T y) :=
    (commute_left_right x y).map R
  let p := logSum N m z (fun i => of ℚ G (g i))
  have hs : logSum N m z (fun i => Δ (of ℚ G (g i))) = L p + T p := by
    unfold p
    rw [map_logSum, map_logSum]
    have he (a : G) : logN N (Δ (of ℚ G a)) =
        logN N (L (of ℚ G a)) + logN N (T (of ℚ G a)) := by
      rw [← logN_mul hJ (nL a) (nT a) (hc _ _)]
      dsimp only [Δ, L, T, AlgHom.comp_apply]
      rw [← map_mul, left_right_of, diagonal, induced_of]
      rfl
    simp only [logSum, he, smul_add, Finset.sum_add_distrib]
  have hl : IsNilpotent (L p) := by
    unfold p
    rw [map_logSum]
    exact nil_of_mem hJ (logSum_mem (fun i => nL (g i)) _ _ _)
  have ht : IsNilpotent (T p) := by
    unfold p
    rw [map_logSum]
    exact nil_of_mem hJ (logSum_mem (fun i => nT (g i)) _ _ _)
  apply (red_eq (G × G) N).mp
  rw [map_mul]
  change Δ (series N m z g) = L (series N m z g) * T (series N m z g)
  rw [map_series Δ hJ nΔ, map_series L hJ nL, map_series T hJ nT,
    hs, IsNilpotent.exp_add_of_commute (hc p p) hl ht]
  unfold p
  rw [map_logSum, map_logSum]

end

end DimTor.Grp.Bound
