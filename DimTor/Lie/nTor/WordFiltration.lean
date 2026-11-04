import DimTor.Lie.pTor.Homogeneous
import Mathlib.Algebra.Lie.Nilpotent

/-! # Lower central terms as spans of long Lie words -/

namespace DimTor.Lie.nTor.WordFiltration

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor

universe u v w

variable {R : Type u} [CommRing R] {X : Type v}

/-- The span of bracket trees having at least the prescribed number of inputs. -/
def degreeAtLeast (n : ℕ) : Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R (Dynkin.eval (FreeLieAlgebra.of R) ''
    {t : FreeMagma X | n ≤ t.length})

theorem degreeAtLeast_anti {m n : ℕ} (h : m ≤ n) :
    degreeAtLeast (R := R) (X := X) n ≤ degreeAtLeast m :=
  Submodule.span_mono (Set.image_mono fun _ ht => h.trans ht)

theorem lie_mem_degreeAtLeast {m n : ℕ} {x y : FreeLieAlgebra R X}
    (hx : x ∈ degreeAtLeast m) (hy : y ∈ degreeAtLeast n) :
    ⁅x, y⁆ ∈ degreeAtLeast (m + n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      exact Submodule.subset_span ⟨FreeMagma.mul s t, Nat.add_le_add hs ht, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [lie_add]
      exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      rw [lie_smul]
      exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_lie]
    exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    rw [smul_lie]
    exact Submodule.smul_mem _ r hx

theorem mem_degreeAtLeast_one (z : FreeLieAlgebra R X) : z ∈ degreeAtLeast 1 := by
  let S : LieSubalgebra R (FreeLieAlgebra R X) :=
    { degreeAtLeast (R := R) (X := X) 1 with
      lie_mem' := fun hx hy => degreeAtLeast_anti (by omega : 1 ≤ 1 + 1)
        (lie_mem_degreeAtLeast hx hy) }
  have hgen (i : X) : FreeLieAlgebra.of R i ∈ S :=
    Submodule.subset_span ⟨FreeMagma.of i, by simp [FreeMagma.length], rfl⟩
  let f := FreeLieAlgebra.lift R (fun i => (⟨FreeLieAlgebra.of R i, hgen i⟩ : S))
  have hf : S.incl.comp f = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [f]
  have he : (f z : FreeLieAlgebra R X) = z := DFunLike.congr_fun hf z
  rw [← he]
  exact (f z).property

/-- Every lower central element is a linear combination of sufficiently long
bracket trees in the free generators. -/
theorem lowerCentralSeries_le (n : ℕ) :
    (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
      (FreeLieAlgebra R X) n).toSubmodule ≤ degreeAtLeast (n + 1) := by
  induction n with
  | zero => exact fun z _ => mem_degreeAtLeast_one z
  | succ n ih =>
    intro z hz
    rw [LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, _, y, hy, rfl⟩ := hz
      simpa only [Nat.add_comm 1] using
        lie_mem_degreeAtLeast (mem_degreeAtLeast_one x) (ih hy)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ r hx

/-- To kill a lower central term, it suffices to kill all long generator trees. -/
theorem lowerCentralSeries_le_ker {M : Type w} [AddCommGroup M] [Module R M]
    (χ : FreeLieAlgebra R X →ₗ[R] M) (n : ℕ)
    (hχ : ∀ t : FreeMagma X, n + 1 ≤ t.length →
      χ (Dynkin.eval (FreeLieAlgebra.of R) t) = 0) :
    (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
      (FreeLieAlgebra R X) n).toSubmodule ≤ LinearMap.ker χ := by
  apply (lowerCentralSeries_le n).trans
  rw [degreeAtLeast, Submodule.span_le]
  rintro _ ⟨t, ht, rfl⟩
  exact hχ t ht

end

end DimTor.Lie.nTor.WordFiltration
