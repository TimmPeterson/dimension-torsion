import DimTor.Lie.pTor.Homogeneous

/-! # Spans of Lie words with prescribed length and input weight -/

namespace DimTor.Lie.nTor.WeightedWords

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor

variable {R L X : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

def span (f : X → L) (w : X → ℕ) (k l : ℕ) : Submodule R L :=
  Submodule.span R (Dynkin.eval f '' {t : FreeMagma X | t.length = k ∧ Dynkin.weight w t = l})

theorem eval_mem (f : X → L) (w : X → ℕ) (t : FreeMagma X) :
    Dynkin.eval f t ∈ span (R := R) f w t.length (Dynkin.weight w t) :=
  Submodule.subset_span ⟨t, ⟨rfl, rfl⟩, rfl⟩

theorem input_mem (f : X → L) (w : X → ℕ) (x : X) :
    f x ∈ span (R := R) f w 1 (w x) := eval_mem f w (FreeMagma.of x)

theorem lie_mem (f : X → L) (w : X → ℕ) {k l k' l' : ℕ} {x y : L}
    (hx : x ∈ span (R := R) f w k l) (hy : y ∈ span (R := R) f w k' l') :
    ⁅x, y⁆ ∈ span (R := R) f w (k + k') (l + l') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hy
      exact Submodule.subset_span ⟨FreeMagma.mul s t,
        ⟨congrArg₂ (· + ·) hs ht, congrArg₂ (· + ·) hs' ht'⟩, rfl⟩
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

theorem eval_mem_of_inputs {Y : Type*} (f : X → L) (w : X → ℕ)
    (g : Y → L) (v : Y → ℕ) (hf : ∀ x, f x ∈ span (R := R) g v 1 (w x))
    (t : FreeMagma X) :
    Dynkin.eval f t ∈ span (R := R) g v t.length (Dynkin.weight w t) := by
  induction t using FreeMagma.rec with
  | of x => exact hf x
  | mul s t hs ht => exact lie_mem g v hs ht

/-- A homomorphism preserves the two indices when it sends each input to the
span of inputs of the same weight. -/
theorem map_mem {M Y : Type*} [LieRing M] [LieAlgebra R M]
    (φ : L →ₗ⁅R⁆ M) (f : X → L) (w : X → ℕ) (g : Y → M) (v : Y → ℕ)
    (hf : ∀ x, φ (f x) ∈ span (R := R) g v 1 (w x))
    {k l : ℕ} {z : L} (hz : z ∈ span (R := R) f w k l) :
    φ z ∈ span (R := R) g v k l := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ⟨rfl, rfl⟩, rfl⟩ := hz
    rw [Dynkin.eval_natural]
    exact eval_mem_of_inputs (φ ∘ f) w g v hf t
  | zero => simpa only [map_zero] using Submodule.zero_mem (span (R := R) g v k l)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

end

end DimTor.Lie.nTor.WeightedWords
