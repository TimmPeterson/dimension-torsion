import DimTor.Lie.pTor.IdealCharacters
import DimTor.Lie.pTor.FilteredWords
import Mathlib.Algebra.MonoidAlgebra.Support

/-! # Linear characters of associative expansions of free Lie words -/

namespace DimTor.Lie.pTor.WordCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {R : Type u} [CommRing R] {X : Type v}
variable {M : Type w} [AddCommGroup M] [Module R M]

abbrev Algebra (R : Type u) (X : Type v) [CommRing R] :=
  MonoidAlgebra R (FreeMonoid X)

def generator (i : X) : Algebra R X := MonoidAlgebra.single (FreeMonoid.of i) 1

def expansion : FreeLieAlgebra R X →ₗ⁅R⁆ Algebra R X :=
  FreeLieAlgebra.lift R generator

@[simp]
theorem expansion_of (i : X) : expansion (FreeLieAlgebra.of R i) = generator i :=
  FreeLieAlgebra.lift_of_apply _ _

theorem expansion_wordAction (xs : List X) (z : FreeLieAlgebra R X) :
    expansion (Dynkin.wordAction (R := R) (FreeLieAlgebra.of R) xs z) =
      Dynkin.wordAction (R := R) (generator (R := R)) xs (expansion z) := by
  rw [Dynkin.wordAction_natural]
  have h : expansion (R := R) (X := X) ∘ FreeLieAlgebra.of R = generator := by
    funext i
    exact expansion_of i
  rw [h]

def linear (f : List X → M) : Algebra R X →ₗ[R] M :=
  Finsupp.linearCombination R (fun xs => f xs.toList)

@[simp]
theorem linear_single (f : List X → M) (xs : FreeMonoid X) (r : R) :
    linear f (MonoidAlgebra.single xs r) = r • f xs.toList :=
  Finsupp.linearCombination_single _ _ _

theorem linear_eq_of_support (f g : List X → M) (P : Algebra R X)
    (h : ∀ xs ∈ P.support, f xs.toList = g xs.toList) : linear f P = linear g P := by
  classical
  exact Finset.sum_congr rfl (fun xs hx => congrArg (fun z => P xs • z) (h xs hx))

theorem linear_zero_of_support (f : List X → M) (P : Algebra R X)
    (h : ∀ xs ∈ P.support, f xs.toList = 0) : linear f P = 0 := by
  classical
  change P.sum (fun xs r => r • f xs.toList) = 0
  exact Finset.sum_eq_zero (fun xs hx => by simp only [h xs hx, smul_zero])

/-- Every associative term in a successive bracket has the same inputs. -/
theorem multiset_wordAction (t : FreeMagma X) (xs : List X)
    (ys : FreeMonoid X)
    (hy : ys ∈ (Dynkin.wordAction (R := R) (generator (R := R)) xs
      (Dynkin.expand (R := R) t)).support) :
    (ys.toList : Multiset X) =
      Dynkin.weight (fun i : X => ({i} : Multiset X)) t + (xs : Multiset X) := by
  obtain ⟨s, hs, hd⟩ := Dynkin.exists_wordAction_tree (R := R) (generator (R := R)) xs t
  change Dynkin.wordAction (R := R) generator xs (Dynkin.expand (R := R) t) =
    Dynkin.expand (R := R) s at hs
  rw [hs] at hy
  exact (Dynkin.multiset_of_mem_expand_support s ys hy).trans hd

/-- Associative polynomials supported in words of length at least `n`. -/
def lengthAtLeast (n : ℕ) : Submodule R (Algebra R X) := by
  classical
  exact Finsupp.supported R R {xs | n ≤ xs.toList.length}

theorem mem_lengthAtLeast (n : ℕ) (P : Algebra R X) :
    P ∈ lengthAtLeast n ↔ ∀ xs ∈ P.support, n ≤ xs.toList.length := by
  classical
  exact Finsupp.mem_supported R P

theorem lengthAtLeast_anti {m n : ℕ} (h : m ≤ n) :
    lengthAtLeast (R := R) (X := X) n ≤ lengthAtLeast m := by
  intro P hP
  rw [mem_lengthAtLeast] at hP ⊢
  exact fun xs hx => h.trans (hP xs hx)

theorem mul_mem_lengthAtLeast {m n : ℕ} {P Q : Algebra R X}
    (hP : P ∈ lengthAtLeast m) (hQ : Q ∈ lengthAtLeast n) :
    P * Q ∈ lengthAtLeast (m + n) := by
  classical
  rw [mem_lengthAtLeast] at hP hQ ⊢
  intro xs hx
  obtain ⟨ys, hy, zs, hz, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_mul _ _ hx)
  simpa only [FreeMonoid.toList_mul, List.length_append] using
    Nat.add_le_add (hP ys hy) (hQ zs hz)

theorem lie_mem_lengthAtLeast {m n : ℕ} {P Q : Algebra R X}
    (hP : P ∈ lengthAtLeast m) (hQ : Q ∈ lengthAtLeast n) :
    ⁅P, Q⁆ ∈ lengthAtLeast (m + n) := by
  apply Submodule.sub_mem
  · exact mul_mem_lengthAtLeast hP hQ
  · simpa only [Nat.add_comm] using mul_mem_lengthAtLeast hQ hP

theorem expansion_mem_lengthAtLeast_one (z : FreeLieAlgebra R X) :
    expansion z ∈ lengthAtLeast 1 := by
  let S : LieSubalgebra R (Algebra R X) :=
    { lengthAtLeast (R := R) (X := X) 1 with
      lie_mem' := fun hx hy => lengthAtLeast_anti (by omega : 1 ≤ 1 + 1)
        (lie_mem_lengthAtLeast hx hy) }
  have hgen (i : X) : generator (R := R) i ∈ S := by
    change generator (R := R) i ∈ lengthAtLeast 1
    rw [mem_lengthAtLeast]
    intro xs hx
    have h : xs = FreeMonoid.of i := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    subst xs
    exact le_rfl
  let f := FreeLieAlgebra.lift R (fun i => (⟨generator i, hgen i⟩ : S))
  have hf : S.incl.comp f = expansion := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [f]
  have he : (f z : Algebra R X) = expansion z := DFunLike.congr_fun hf z
  rw [← he]
  exact (f z).property

theorem expansion_lowerCentralSeries (n : ℕ) (z : FreeLieAlgebra R X)
    (hz : z ∈ LieModule.lowerCentralSeries R (FreeLieAlgebra R X) (FreeLieAlgebra R X) n) :
    expansion z ∈ lengthAtLeast (n + 1) := by
  induction n generalizing z with
  | zero => exact expansion_mem_lengthAtLeast_one z
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ] at hz
    change z ∈ (⁅(⊤ : LieIdeal R (FreeLieAlgebra R X)),
      LieModule.lowerCentralSeries R (FreeLieAlgebra R X) (FreeLieAlgebra R X) n⁆).toSubmodule at hz
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, _, y, hy, rfl⟩ := hz
      rw [LieHom.map_lie]
      simpa only [Nat.add_comm 1] using
        lie_mem_lengthAtLeast (expansion_mem_lengthAtLeast_one x) (ih y hy)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem character_lowerCentralSeries (f : List X → M) (n : ℕ)
    (hf : ∀ xs, n < xs.length → f xs = 0)
    (z : FreeLieAlgebra R X)
    (hz : z ∈ LieModule.lowerCentralSeries R (FreeLieAlgebra R X) (FreeLieAlgebra R X) n) :
    linear f (expansion z) = 0 :=
  linear_zero_of_support f _ fun xs hx => hf xs.toList
    ((mem_lengthAtLeast _ _).mp (expansion_lowerCentralSeries n z hz) xs hx)

end

end DimTor.Lie.pTor.WordCharacters
