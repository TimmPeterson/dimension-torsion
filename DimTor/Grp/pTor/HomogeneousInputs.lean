import DimTor.Grp.pTor.DegreeCharacter

/-! # Substituting linear Lie polynomials in a homogeneous word -/

namespace DimTor.Grp.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor

variable {X Y L : Type*} [LieRing L]

def homogeneousSpan (f : X → L) (n : ℕ) : Submodule ℤ L :=
  Submodule.span ℤ (Dynkin.eval f '' {t : FreeMagma X | t.length = n})

theorem homogeneousSpan_generator (f : X → L) (x : X) : f x ∈ homogeneousSpan f 1 :=
  Submodule.subset_span ⟨.of x, rfl, rfl⟩

theorem homogeneousSpan_lie (f : X → L) {m n : ℕ} {x y : L}
    (hx : x ∈ homogeneousSpan f m) (hy : y ∈ homogeneousSpan f n) :
    ⁅x, y⁆ ∈ homogeneousSpan f (m + n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      exact Submodule.subset_span ⟨.mul s t, congrArg₂ (· + ·) hs ht, rfl⟩
    | zero => simpa only [lie_zero] using (homogeneousSpan f (m + n)).zero_mem
    | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ r hy
  | zero => simpa only [zero_lie] using (homogeneousSpan f (m + n)).zero_mem
  | add x z _ _ hx hz => rw [add_lie]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

theorem homogeneousSpan_eval (f : X → L) (g : Y → L)
    (hg : ∀ i, g i ∈ homogeneousSpan f 1) (t : FreeMagma Y) :
    Dynkin.eval g t ∈ homogeneousSpan f t.length := by
  induction t using FreeMagma.rec with
  | of i => exact hg i
  | mul s t hs ht => exact homogeneousSpan_lie f hs ht

end

end DimTor.Grp.pTor
