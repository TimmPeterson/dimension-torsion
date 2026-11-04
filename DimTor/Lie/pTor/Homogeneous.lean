import DimTor.Lie.pTor.Multidegree

/-!
# Homogeneous Dynkin lifts

Dynkin projection preserves the multiset of letters. This records homogeneity
in the free Lie algebra itself, without assuming that its associative expansion
is injective.
-/

namespace DimTor.Lie.pTor.Dynkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {R : Type u} {X : Type v} {L : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

theorem exists_wordAction_tree (f : X → L) (xs : List X) (t : FreeMagma X) :
    ∃ s : FreeMagma X,
      wordAction (R := R) f xs (eval f t) = eval f s ∧
      weight (fun i : X => ({i} : Multiset X)) s =
        weight (fun i : X => ({i} : Multiset X)) t + (xs : Multiset X) := by
  induction xs generalizing t with
  | nil => exact ⟨t, rfl, (add_zero _).symm⟩
  | cons i xs ih =>
    obtain ⟨s, hs, hd⟩ := ih (FreeMagma.mul t (FreeMagma.of i))
    refine ⟨s, ?_, ?_⟩
    · simpa only [wordAction_cons, eval] using hs
    · simpa [weight, add_assoc] using hd

/-- A weighted first-letter Dynkin map preserves the multiset of a word. -/
theorem word_mem_span_multidegree (f : X → L) (w : X → R) (xs : List X) :
    word (R := R) f (fun i => w i • f i) xs ∈
      Submodule.span R (eval f ''
        {t | weight (fun i : X => ({i} : Multiset X)) t = (xs : Multiset X)}) := by
  cases xs with
  | nil => exact Submodule.zero_mem _
  | cons i xs =>
    obtain ⟨s, hs, hd⟩ := exists_wordAction_tree (R := R) f xs (FreeMagma.of i)
    change wordAction f xs (w i • f i) ∈ _
    rw [_root_.map_smul]
    apply Submodule.smul_mem
    change wordAction f xs (eval f (FreeMagma.of i)) ∈ _
    rw [hs]
    apply Submodule.subset_span
    refine ⟨s, ?_, rfl⟩
    simpa [weight] using hd

/-- Homogeneous associative polynomials have homogeneous Dynkin lifts. -/
theorem map_mem_span_multidegree (f : X → L) (w : X → R) (d : Multiset X)
    (P : MonoidAlgebra R (FreeMonoid X))
    (hP : ∀ xs ∈ P.support, (xs.toList : Multiset X) = d) :
    map f (fun i => w i • f i) P ∈
      Submodule.span R (eval f ''
        {t | weight (fun i : X => ({i} : Multiset X)) t = d}) := by
  classical
  change P.sum (fun xs r => r • word f (fun i => w i • f i) xs.toList) ∈ _
  apply Submodule.sum_mem
  intro xs hxs
  apply Submodule.smul_mem
  simpa only [hP xs hxs] using word_mem_span_multidegree f w xs.toList

@[simp]
theorem card_weight_singleton (t : FreeMagma X) :
    (weight (fun i : X => ({i} : Multiset X)) t).card = t.length := by
  induction t using FreeMagma.rec with
  | of i => rfl
  | mul s t ih ih' => simp only [weight, Multiset.card_add, ih, ih', FreeMagma.length]

theorem eval_natural {M : Type*} [LieRing M] [LieAlgebra R M]
    (h : L →ₗ⁅R⁆ M) (f : X → L) (t : FreeMagma X) :
    h (eval f t) = eval (h ∘ f) t := by
  induction t using FreeMagma.rec with
  | of i => rfl
  | mul s t ih ih' => simp only [eval, LieHom.map_lie, ih, ih']

@[simp]
theorem lift_eval (f : X → L) (t : FreeMagma X) :
    FreeLieAlgebra.lift R f (eval (FreeLieAlgebra.of R) t) = eval f t := by
  rw [eval_natural]
  congr 1
  funext i
  exact FreeLieAlgebra.lift_of_apply f i

/-- The ordinary Dynkin identity holds on the homogeneous span in the free Lie
algebra, including over rings where scalar cancellation is unavailable. -/
theorem dynkin_on_homogeneous_span (f : X → L) (n : ℕ)
    {z : FreeLieAlgebra R X}
    (hz : z ∈ Submodule.span R
      (eval (FreeLieAlgebra.of R) '' {t : FreeMagma X | t.length = n})) :
    map f f (FreeLieAlgebra.lift R
      (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z) =
        n • FreeLieAlgebra.lift R f z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    rw [lift_eval, lift_eval]
    exact (dynkin f t).trans (by rw [ht])
  | zero => simp
  | add z z' _ _ ih ih' => simp only [_root_.map_add, ih, ih', smul_add]
  | smul r z _ ih =>
    simp only [_root_.map_smul, ih]
    exact smul_comm r n _

theorem dynkin_on_multidegree_span (f : X → L) (d : Multiset X)
    {z : FreeLieAlgebra R X}
    (hz : z ∈ Submodule.span R (eval (FreeLieAlgebra.of R) ''
      {t | weight (fun i : X => ({i} : Multiset X)) t = d})) :
    map f f (FreeLieAlgebra.lift R
      (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) z) =
        d.card • FreeLieAlgebra.lift R f z := by
  apply dynkin_on_homogeneous_span f d.card
  apply Submodule.span_mono (Set.image_mono ?_) hz
  intro t ht
  change t.length = d.card
  rw [← card_weight_singleton t, ht]

end

end DimTor.Lie.pTor.Dynkin
