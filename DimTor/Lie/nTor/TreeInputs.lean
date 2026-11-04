import DimTor.Lie.pTor.Substitution

/-! # The multiset of inputs of a bracket tree -/

namespace DimTor.Lie.nTor.TreeInputs

open pTor

variable {X Y : Type*}

def inputs (t : FreeMagma X) : Multiset X := Dynkin.weight (fun x => ({x} : Multiset X)) t

@[simp] theorem card_inputs (t : FreeMagma X) : (inputs t).card = t.length :=
  Dynkin.card_weight_singleton t

theorem inputs_map (f : X → Y) (t : FreeMagma X) :
    inputs (FreeMagma.map f t) = (inputs t).map f := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul s t hs ht =>
    change inputs (FreeMagma.map f s) + inputs (FreeMagma.map f t) =
      (inputs s + inputs t).map f
    rw [hs, ht, Multiset.map_add]

theorem sum_weight (w : X → ℕ) (t : FreeMagma X) :
    ((inputs t).map w).sum = Dynkin.weight w t := by
  induction t using FreeMagma.rec with
  | of x => simp [inputs, Dynkin.weight]
  | mul s t hs ht =>
    simpa only [inputs, Dynkin.weight, Multiset.map_add, Multiset.sum_add] using
      congrArg₂ (· + ·) hs ht

theorem eval_congr {L : Type*} [LieRing L] (f g : X → L) (t : FreeMagma X)
    (h : ∀ x ∈ inputs t, f x = g x) : Dynkin.eval f t = Dynkin.eval g t := by
  induction t using FreeMagma.rec with
  | of x => exact h x (by simp [inputs, Dynkin.weight])
  | mul s t hs ht =>
    exact congrArg₂ (fun x y => ⁅x, y⁆)
      (hs (fun x hx => h x (Multiset.mem_add.mpr (Or.inl hx))))
      (ht (fun x hx => h x (Multiset.mem_add.mpr (Or.inr hx))))

end DimTor.Lie.nTor.TreeInputs
