import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Replacing the entries of a multilinear tuple one at a time -/

namespace DimTor.Lie.nTor.TuplePaths

universe u v w

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {n : ℕ}

/-- Entries before the cut have been replaced by the second tuple. -/
def frame (f g : Fin n → M) (r : ℕ) (i : Fin n) : M :=
  if (i : ℕ) < r then g i else f i

/-- One replacement is encoded by the difference in its changing entry. -/
def link (f g : Fin n → M) (i : Fin n) : Fin n → M :=
  Function.update (frame f g i) i (f i - g i)

omit [AddCommGroup M] in
@[simp]
theorem frame_zero (f g : Fin n → M) : frame f g 0 = f := by
  funext i
  simp [frame]

omit [AddCommGroup M] in
@[simp]
theorem frame_card (f g : Fin n → M) : frame f g n = g := by
  funext i
  simp [frame, i.isLt]

omit [AddCommGroup M] in
theorem update_frame_self (f g : Fin n → M) (i : Fin n) :
    Function.update (frame f g i) i (f i) = frame f g i := by
  have h : frame f g i i = f i := by simp [frame]
  rw [← h, Function.update_eq_self]

omit [AddCommGroup M] in
theorem frame_succ (f g : Fin n → M) (i : Fin n) :
    frame f g (i + 1) = Function.update (frame f g i) i (g i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [frame]
  · rw [Function.update_of_ne hji]
    have hval : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
    have hcmp : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < i := by omega
    simp only [frame, hcmp]

theorem map_link (F : MultilinearMap R (fun _ : Fin n => M) N)
    (f g : Fin n → M) (i : Fin n) :
    F (link f g i) = F (frame f g i) - F (frame f g (i + 1)) := by
  rw [link, MultilinearMap.map_update_sub, update_frame_self, ← frame_succ]

/-- Telescoping gives a linear combination of the replacement tuples for any
multilinear operation, including tensor products and multilinear Lie words. -/
theorem sum_map_link (F : MultilinearMap R (fun _ : Fin n => M) N)
    (f g : Fin n → M) :
    (∑ i, F (link f g i)) = F f - F g := by
  simp only [map_link]
  calc
    _ = ∑ r ∈ Finset.range n, (F (frame f g r) - F (frame f g (r + 1))) :=
      Fin.sum_univ_eq_sum_range (fun r => F (frame f g r) - F (frame f g (r + 1))) n
    _ = _ := by
      simpa only [frame_zero, frame_card] using
        Finset.sum_range_sub' (fun r => F (frame f g r)) n

end DimTor.Lie.nTor.TuplePaths
