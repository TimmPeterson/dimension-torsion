import DimTor.Lie.pTor.MultilinearEvaluation
import DimTor.Lie.pTor.WordCharacters

/-! # Substitution and word length -/

namespace DimTor.Lie.nTor.WordLength

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters

variable {R : Type*} [CommRing R] {X Y : Type*}

theorem generator_mem (x : X) : generator (R := R) x ∈ lengthAtLeast 1 := by
  rw [mem_lengthAtLeast]
  intro xs hx
  have h : xs = FreeMonoid.of x := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  subst xs
  exact le_rfl

theorem product_mem (f : X → Algebra R Y) (hf : ∀ x, f x ∈ lengthAtLeast 1) (xs : List X) :
    (xs.map f).prod ∈ lengthAtLeast xs.length := by
  induction xs with
  | nil =>
    rw [mem_lengthAtLeast]
    exact fun _ _ => Nat.zero_le _
  | cons x xs ih =>
    simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm 1] using
      mul_mem_lengthAtLeast (hf x) ih

theorem substitution_mem (f : X → Algebra R Y) (hf : ∀ x, f x ∈ lengthAtLeast 1)
    {P : Algebra R X} {n : ℕ} (hP : P ∈ lengthAtLeast n) :
    associativeEval f P ∈ lengthAtLeast n := by
  classical
  rw [associativeEval_eq_sum]
  apply Submodule.sum_mem
  intro xs hx
  apply Submodule.smul_mem
  exact lengthAtLeast_anti ((mem_lengthAtLeast _ _).mp hP xs hx) (product_mem f hf xs.toList)

theorem eval_mem (f : X → Algebra R Y) (hf : ∀ x, f x ∈ lengthAtLeast 1)
    (t : FreeMagma X) : Dynkin.eval f t ∈ lengthAtLeast t.length := by
  induction t using FreeMagma.rec with
  | of x => exact hf x
  | mul s t hs ht => exact lie_mem_lengthAtLeast hs ht

theorem coefficient_zero {P : Algebra R X} {n : ℕ} (hP : P ∈ lengthAtLeast n)
    (xs : FreeMonoid X) (hx : xs.toList.length < n) : P xs = 0 := by
  classical
  by_contra hs
  exact (Nat.not_le_of_gt hx)
    ((mem_lengthAtLeast _ _).mp hP xs (Finsupp.mem_support_iff.mpr hs))

end

end DimTor.Lie.nTor.WordLength
