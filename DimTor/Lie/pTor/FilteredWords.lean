import DimTor.Lie.Definitions
import DimTor.Lie.pTor.Homogeneous

/-!
# Filtration bounds for words with prescribed input weights

A letter in `γ_(w+1)` contributes `w+1` to both associative augmentation
degree and Lie bracket length. These bounds apply to marked inputs after
they have been represented by brackets in the eventual Lie presentation.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {R : Type u} {X : Type v} {L : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The lower central filtration is compatible with brackets. Mathlib's indices
are one less than the usual bracket lengths. -/
theorem lie_mem_lowerCentralSeries {m n : ℕ} {x y : L}
    (hx : x ∈ LieModule.lowerCentralSeries R L L m)
    (hy : y ∈ LieModule.lowerCentralSeries R L L n) :
    ⁅x, y⁆ ∈ LieModule.lowerCentralSeries R L L (m + n + 1) := by
  induction m generalizing n x y with
  | zero =>
    simpa only [Nat.zero_add, LieModule.lowerCentralSeries_succ] using
      LieSubmodule.lie_mem_lie (show x ∈ (⊤ : LieIdeal R L) from trivial) hy
  | succ m ih =>
    rw [LieModule.lowerCentralSeries_succ] at hx
    change x ∈ (⁅(⊤ : LieIdeal R L), LieModule.lowerCentralSeries R L L m⁆).toSubmodule at hx
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, _, b, hb, rfl⟩ := hx
      rw [lie_lie]
      apply (LieModule.lowerCentralSeries R L L (m + 1 + n + 1)).sub_mem
      · have h := LieSubmodule.lie_mem_lie
          (show a ∈ (⊤ : LieIdeal R L) from trivial) (ih hb hy)
        simpa only [← LieModule.lowerCentralSeries_succ, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using h
      · have h : ⁅a, y⁆ ∈ LieModule.lowerCentralSeries R L L (n + 1) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (show a ∈ (⊤ : LieIdeal R L) from trivial) hy
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih hb h
    | zero => simp
    | add x x' _ _ ih ih' =>
      rw [add_lie]
      exact (LieModule.lowerCentralSeries R L L (m + 1 + n + 1)).add_mem ih ih'
    | smul r x _ ih =>
      rw [smul_lie]
      exact (LieModule.lowerCentralSeries R L L (m + 1 + n + 1)).smul_mem r ih

namespace Dynkin

theorem eval_mem_lowerCentralSeries (f : X → L) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries R L L (w i)) (t : FreeMagma X) :
    eval f t ∈ LieModule.lowerCentralSeries R L L (weight (fun i => w i + 1) t - 1) := by
  have hpos (s : FreeMagma X) : 0 < weight (fun i => w i + 1) s := by
    induction s using FreeMagma.rec with
    | of i => exact Nat.succ_pos _
    | mul a b ha hb => exact Nat.add_pos_left ha _
  induction t using FreeMagma.rec with
  | of i => simpa only [eval, weight, Nat.add_sub_cancel] using hf i
  | mul a b ha hb =>
    have h := lie_mem_lowerCentralSeries ha hb
    have hwa := hpos a
    have hwb := hpos b
    simpa only [eval, weight, show
      weight (fun i => w i + 1) a - 1 + (weight (fun i => w i + 1) b - 1) + 1 =
        weight (fun i => w i + 1) a + weight (fun i => w i + 1) b - 1 by omega] using h

theorem wordAction_mem_lowerCentralSeries (f : X → L) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries R L L (w i))
    (xs : List X) {m : ℕ} {z : L} (hz : z ∈ LieModule.lowerCentralSeries R L L m) :
    wordAction (R := R) f xs z ∈
      LieModule.lowerCentralSeries R L L (m + (xs.map (fun i => w i + 1)).sum) := by
  induction xs generalizing m z with
  | nil => simpa only [wordAction_nil, List.map_nil, List.sum_nil, Nat.add_zero] using hz
  | cons i xs ih =>
    rw [wordAction_cons]
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
      ih (lie_mem_lowerCentralSeries hz (hf i))

theorem word_mem_lowerCentralSeries (f : X → L) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries R L L (w i)) (xs : List X) :
    word (R := R) f f xs ∈
      LieModule.lowerCentralSeries R L L ((xs.map (fun i => w i + 1)).sum - 1) := by
  cases xs with
  | nil => exact LieSubmodule.zero_mem _
  | cons i xs =>
    change wordAction f xs (f i) ∈ _
    convert wordAction_mem_lowerCentralSeries f w hf xs (hf i) using 1
    simp only [List.map_cons, List.sum_cons]
    congr 1
    omega

/-- A support bound suffices; the polynomial need not be homogeneous. -/
theorem map_mem_lowerCentralSeries (f : X → L) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries R L L (w i))
    (P : MonoidAlgebra R (FreeMonoid X)) (n : ℕ)
    (hP : ∀ xs ∈ P.support, n ≤ (xs.toList.map (fun i => w i + 1)).sum) :
    map f f P ∈ LieModule.lowerCentralSeries R L L (n - 1) := by
  classical
  change P.sum (fun xs r => r • word f f xs.toList) ∈ _
  apply (LieModule.lowerCentralSeries R L L (n - 1)).toSubmodule.sum_mem
  intro xs hxs
  apply (LieModule.lowerCentralSeries R L L (n - 1)).smul_mem
  exact LieModule.antitone_lowerCentralSeries R L L (Nat.sub_le_sub_right (hP xs hxs) 1)
    (word_mem_lowerCentralSeries f w hf xs.toList)

end Dynkin

section AssociativeEvaluation

variable {A : Type*} [Ring A] [Algebra R A]

/-- Evaluate a noncommutative polynomial in an associative algebra. -/
def associativeEval (f : X → A) : MonoidAlgebra R (FreeMonoid X) →ₐ[R] A :=
  MonoidAlgebra.lift R _ _ (FreeMonoid.lift f)

@[simp]
theorem associativeEval_single (f : X → A) (xs : FreeMonoid X) (r : R) :
    associativeEval f (MonoidAlgebra.single xs r) = r • (xs.toList.map f).prod := by
  rw [associativeEval, MonoidAlgebra.lift_single]
  exact congrArg (fun z => r • z) (FreeMonoid.lift_ofList f xs.toList)

theorem associativeEval_lift (f : X → A) (z : FreeLieAlgebra R X) :
    associativeEval f (FreeLieAlgebra.lift R
      (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z) =
        FreeLieAlgebra.lift R f z := by
  have h : (associativeEval f).toLieHom.comp
      (FreeLieAlgebra.lift R (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R))) =
        FreeLieAlgebra.lift R f := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp
  exact DFunLike.congr_fun h z

theorem associativeEval_natural {B : Type*} [Ring B] [Algebra R B]
    (h : A →ₐ[R] B) (f : X → A) (P : MonoidAlgebra R (FreeMonoid X)) :
    h (associativeEval f P) = associativeEval (h ∘ f) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih']
  | single xs r =>
    simp only [associativeEval_single, map_smul, map_list_prod, List.map_map]

theorem product_mem_ideal_pow (I : Ideal A) [I.IsTwoSided] (f : X → A) (w : X → ℕ)
    (hf : ∀ i, f i ∈ I ^ w i) (xs : List X) :
    (xs.map f).prod ∈ I ^ (xs.map w).sum := by
  induction xs with
  | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul (hf i) ih

theorem associativeEval_mem_ideal_pow (I : Ideal A) [I.IsTwoSided]
    (f : X → A) (w : X → ℕ) (hf : ∀ i, f i ∈ I ^ w i)
    (P : MonoidAlgebra R (FreeMonoid X)) (n : ℕ)
    (hP : ∀ xs ∈ P.support, n ≤ (xs.toList.map w).sum) :
    associativeEval f P ∈ I ^ n := by
  classical
  rw [associativeEval, MonoidAlgebra.lift_apply]
  apply (I ^ n).sum_mem
  intro xs hxs
  dsimp only
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  rw [show (FreeMonoid.lift f) xs = (xs.toList.map f).prod from
    FreeMonoid.lift_ofList f xs.toList]
  exact I.pow_le_pow_right (hP xs hxs) (product_mem_ideal_pow I f w hf xs.toList)

end AssociativeEvaluation

/-- Associative evaluation agrees with the canonical map to the enveloping algebra. -/
theorem associativeEval_ι (f : X → L) (z : FreeLieAlgebra R X) :
    associativeEval (fun i => UniversalEnvelopingAlgebra.ι R (f i))
      (FreeLieAlgebra.lift R (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z) =
        UniversalEnvelopingAlgebra.ι R (FreeLieAlgebra.lift R f z) := by
  rw [associativeEval_lift]
  have h : FreeLieAlgebra.lift R (fun i => UniversalEnvelopingAlgebra.ι R (f i)) =
      (UniversalEnvelopingAlgebra.ι R).comp (FreeLieAlgebra.lift R f) := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp
  exact DFunLike.congr_fun h z

/-- A support bound in the associative expansion gives a dimension-filtration bound. -/
theorem lift_mem_dimensionSubring_of_support (f : X → L) (w : X → ℕ)
    (hf : ∀ i, f i ∈ LieModule.lowerCentralSeries R L L (w i))
    (z : FreeLieAlgebra R X) (n : ℕ)
    (hz : ∀ xs ∈ (FreeLieAlgebra.lift R
      (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z).support,
      n ≤ (xs.toList.map (fun i => w i + 1)).sum) :
    FreeLieAlgebra.lift R f z ∈ dimensionSubring R L n := by
  rw [mem_dimensionSubring, ← associativeEval_ι]
  exact associativeEval_mem_ideal_pow (UEA.augmentationIdeal R L)
    (fun i => UniversalEnvelopingAlgebra.ι R (f i)) (fun i => w i + 1)
    (fun i => lowerCentralSeries_le_dimensionSubring R L (w i) (hf i)) _ n hz

end

end DimTor.Lie.pTor
