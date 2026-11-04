import DimTor.Grp.Filtration
import DimTor.Grp.LowerCentral
import DimTor.Lie.pTor.Dynkin

/-! # Bracketed group words with prescribed input weights -/

namespace DimTor.Grp.pTor.Words

open DimTor.Lie.pTor
open scoped commutatorElement

variable {X G H : Type*} [Group G] [Group H]

def eval (f : X → G) : FreeMagma X → G
  | .of x => f x
  | .mul s t => ⁅eval f s, eval f t⁆

theorem map_eval (h : G →* H) (f : X → G) (t : FreeMagma X) :
    h (eval f t) = eval (h ∘ f) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul s t hs ht => simp only [eval, map_commutatorElement, hs, ht]

theorem eval_map {Y : Type*} (f : Y → G) (σ : X → Y) (t : FreeMagma X) :
    eval f (FreeMagma.map σ t) = eval (f ∘ σ) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul s t hs ht => exact congrArg₂ (fun x y => ⁅x, y⁆) hs ht

theorem weight_map {Y : Type*} (w : Y → ℕ) (σ : X → Y) (t : FreeMagma X) :
    Dynkin.weight w (FreeMagma.map σ t) = Dynkin.weight (w ∘ σ) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul s t hs ht => exact congrArg₂ (· + ·) hs ht

theorem weight_pos (w : X → ℕ) (hw : ∀ x, 0 < w x) (t : FreeMagma X) :
    0 < Dynkin.weight w t := by
  induction t using FreeMagma.rec with
  | of x => exact hw x
  | mul s t hs ht => exact Nat.add_pos_left hs _

theorem weight_one (t : FreeMagma X) : Dynkin.weight (fun _ : X => (1 : ℕ)) t = t.length := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul s t hs ht => simp only [Dynkin.weight, FreeMagma.length, hs, ht]

/-- A positive input weight is its usual lower-central index, before zero-based indexing. -/
theorem eval_mem_lowerCentralSeries (f : X → G) (w : X → ℕ) (hw : ∀ x, 0 < w x)
    (hf : ∀ x, f x ∈ lowerCentralSeries G (w x - 1)) (t : FreeMagma X) :
    eval f t ∈ lowerCentralSeries G (Dynkin.weight w t - 1) := by
  induction t using FreeMagma.rec with
  | of x => exact hf x
  | mul s t hs ht =>
    have h := commutator_mem_lowerCentralSeries hs ht
    have hws := weight_pos w hw s
    have hwt := weight_pos w hw t
    simpa only [eval, Dynkin.weight, show
      Dynkin.weight w s - 1 + (Dynkin.weight w t - 1) + 1 =
        Dynkin.weight w s + Dynkin.weight w t - 1 by omega] using h

theorem eval_mem_lowerCentralSeries_length (f : X → G) (t : FreeMagma X) :
    eval f t ∈ lowerCentralSeries G (t.length - 1) := by
  simpa only [weight_one] using eval_mem_lowerCentralSeries f (fun _ => 1)
    (fun _ => Nat.zero_lt_one) (fun _ => Subgroup.mem_top _) t

variable {R : Type*} [CommRing R]

theorem eval_mem_dimensionSubgroup (f : X → G) (w : X → ℕ)
    (hf : ∀ x, f x ∈ dimensionSubgroup R G (w x)) (t : FreeMagma X) :
    eval f t ∈ dimensionSubgroup R G (Dynkin.weight w t) := by
  induction t using FreeMagma.rec with
  | of x => exact hf x
  | mul s t hs ht => exact commutator_mem_dimensionSubgroup hs ht

theorem map_eval_sub_one_mem {A : Type*} [Ring A] (f : G →* A)
    (I : Ideal A) [I.IsTwoSided] (g : X → G) (w : X → ℕ)
    (hg : ∀ x, f (g x) - 1 ∈ I ^ w x) (t : FreeMagma X) :
    f (eval g t) - 1 ∈ I ^ Dynkin.weight w t := by
  induction t using FreeMagma.rec with
  | of x => exact hg x
  | mul s t hs ht => exact map_commutator_sub_one_mem f I hs ht

end DimTor.Grp.pTor.Words
