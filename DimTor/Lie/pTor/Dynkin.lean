import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Module

/-!
# Weighted Dynkin maps

Noncommutative polynomials use Mathlib's monoid algebra on the free monoid.
All identities hold in arbitrary Lie algebras over a commutative ring.
-/

namespace DimTor.Lie.pTor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {R : Type u} {X : Type v} {L : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

namespace Dynkin

/-- A word acts by successive brackets on the right. -/
def wordAction (f : X → L) : List X → Module.End R L
  | [] => LinearMap.id
  | i :: xs => (wordAction f xs).comp (-LieAlgebra.ad R L (f i))

@[simp]
theorem wordAction_nil (f : X → L) (z : L) : wordAction (R := R) f [] z = z := rfl

@[simp]
theorem wordAction_cons (f : X → L) (i : X) (xs : List X) (z : L) :
    wordAction (R := R) f (i :: xs) z = wordAction (R := R) f xs ⁅z, f i⁆ := by
  change wordAction (R := R) f xs (-⁅f i, z⁆) = _
  rw [lie_skew]

theorem wordAction_append (f : X → L) (xs ys : List X) :
    wordAction (R := R) f (xs ++ ys) = (wordAction f ys).comp (wordAction f xs) := by
  induction xs with
  | nil => simp [wordAction]
  | cons i xs ih => simp [wordAction, ih, LinearMap.comp_assoc]

/-- The linear extension of the right action of words. -/
def action (f : X → L) : MonoidAlgebra R (FreeMonoid X) →ₗ[R] Module.End R L :=
  Finsupp.linearCombination R (fun xs => wordAction f xs.toList)

@[simp]
theorem action_single (f : X → L) (xs : FreeMonoid X) (r : R) :
    action f (Finsupp.single xs r) = r • wordAction (R := R) f xs.toList :=
  Finsupp.linearCombination_single _ _ _

/-- Concatenation acts in the order appropriate for brackets on the right. -/
theorem action_mul (f : X → L) (P Q : MonoidAlgebra R (FreeMonoid X)) :
    action f (P * Q) = (action (R := R) f Q).comp (action f P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' ih ih' => simp [add_mul, ih, ih', LinearMap.comp_add]
  | single xs r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add Q Q' ih ih' => simp [mul_add, ih, ih', LinearMap.add_comp]
    | single ys s =>
      simp only [MonoidAlgebra.single_mul_single, action_single, FreeMonoid.toList_mul,
        wordAction_append, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

/-- The first letter is evaluated by `g`; subsequent letters act through `f`. -/
def word (f g : X → L) : List X → L
  | [] => 0
  | i :: xs => wordAction (R := R) f xs (g i)

/-- The Dynkin map with independently specified values on the first letter. -/
def map (f g : X → L) : MonoidAlgebra R (FreeMonoid X) →ₗ[R] L :=
  Finsupp.linearCombination R (fun xs => word (R := R) f g xs.toList)

@[simp]
theorem map_single (f g : X → L) (xs : FreeMonoid X) (r : R) :
    map f g (Finsupp.single xs r) = r • word (R := R) f g xs.toList :=
  Finsupp.linearCombination_single _ _ _

/-- The coefficient of the empty word. -/
def constantCoeff : MonoidAlgebra R (FreeMonoid X) →ₗ[R] R := Finsupp.lapply 1

@[simp]
theorem constantCoeff_single [DecidableEq (FreeMonoid X)] (xs : FreeMonoid X) (r : R) :
    constantCoeff (Finsupp.single xs r) = if xs = 1 then r else 0 := by
  classical
  change Finsupp.single xs r 1 = _
  simp [Finsupp.single_apply]

/-- The product rule that turns the Dynkin map into a derivation on Lie polynomials. -/
theorem map_mul (f g : X → L) (P Q : MonoidAlgebra R (FreeMonoid X)) :
    map f g (P * Q) = action (R := R) f Q (map f g P) +
      constantCoeff P • map f g Q := by
  classical
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' ih ih' => simp [add_mul, ih, ih', add_smul]; module
  | single xs r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add Q Q' ih ih' => simp [mul_add, ih, ih', smul_add]; module
    | single ys s =>
      simp only [MonoidAlgebra.single_mul_single, map_single, action_single,
        constantCoeff_single, LinearMap.smul_apply, map_smul]
      cases xs using FreeMonoid.casesOn with
      | h0 => simp [word, mul_smul]
      | ih i xs =>
        have hne : FreeMonoid.of i * xs ≠ 1 := by
          intro h
          have := congrArg FreeMonoid.toList h
          simp at this
        simp only [hne, ite_false, zero_smul, add_zero, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, List.cons_append, word,
          wordAction_append, LinearMap.comp_apply, mul_smul]

theorem constantCoeff_mul (P Q : MonoidAlgebra R (FreeMonoid X)) :
    constantCoeff (P * Q) = constantCoeff P * constantCoeff Q := by
  classical
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' ih ih' => simp [add_mul, ih, ih']
  | single xs r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add Q Q' ih ih' => simp [mul_add, ih, ih']
    | single ys s =>
      have h : xs * ys = 1 ↔ xs = 1 ∧ ys = 1 := by
        constructor
        · intro h
          have := congrArg FreeMonoid.toList h
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one,
            List.append_eq_nil_iff] at this
          exact ⟨FreeMonoid.toList.injective this.1, FreeMonoid.toList.injective this.2⟩
        · rintro ⟨rfl, rfl⟩
          exact one_mul 1
      simp only [MonoidAlgebra.single_mul_single, constantCoeff_single, h]
      split_ifs <;> simp_all

/-- Evaluation of a bracketed word, retaining its tree as a Mathlib free magma. -/
def eval (f : X → L) : FreeMagma X → L
  | .of i => f i
  | .mul a b => ⁅eval f a, eval f b⁆

/-- Associative expansion of a bracketed word. -/
def expand : FreeMagma X → MonoidAlgebra R (FreeMonoid X) :=
  eval (fun i => Finsupp.single (FreeMonoid.of i) (1 : R))

/-- The total weight of the leaves of a bracketed word. -/
def weight {W : Type*} [Add W] (w : X → W) : FreeMagma X → W
  | .of i => w i
  | .mul a b => weight w a + weight w b

@[simp]
theorem constantCoeff_expand (t : FreeMagma X) :
    constantCoeff (expand (R := R) t) = 0 := by
  classical
  induction t using FreeMagma.rec with
  | of i => simp [expand, eval, FreeMonoid.of_ne_one]
  | mul a b ih ih' =>
    change constantCoeff (expand a * expand b - expand b * expand a) = 0
    simp [constantCoeff_mul, mul_comm]

/-- The associative expansion acts by the bracket of the corresponding Lie word. -/
theorem action_expand (f : X → L) (t : FreeMagma X) (z : L) :
    action (R := R) f (expand t) z = ⁅z, eval f t⁆ := by
  induction t using FreeMagma.rec generalizing z with
  | of i => simp [expand, eval, wordAction_cons]
  | mul a b ih ih' =>
    change action f (expand a * expand b - expand b * expand a) z =
      ⁅z, ⁅eval f a, eval f b⁆⁆
    simp only [_root_.map_sub, action_mul, LinearMap.sub_apply, LinearMap.comp_apply, ih, ih']
    rw [lie_lie z (eval f a) (eval f b), ← lie_skew (eval f a) ⁅z, eval f b⁆]
    abel

/-- The weighted Dynkin--Specht--Wever identity, without freeness or torsion assumptions. -/
theorem weighted_dynkin (f : X → L) (w : X → R) (t : FreeMagma X) :
    map (R := R) f (fun i => w i • f i) (expand t) = weight w t • eval f t := by
  induction t using FreeMagma.rec with
  | of i => simp [expand, eval, weight, word, wordAction]
  | mul a b ih ih' =>
    change map f (fun i => w i • f i) (expand a * expand b - expand b * expand a) =
      (weight w a + weight w b) • ⁅eval f a, eval f b⁆
    simp only [_root_.map_sub, map_mul, constantCoeff_expand, zero_smul, add_zero,
      ih, ih', action_expand, smul_lie, add_smul]
    rw [← lie_skew (eval f b) (eval f a), smul_neg, sub_neg_eq_add]

@[simp]
theorem weight_one (t : FreeMagma X) : weight (fun _ : X => (1 : R)) t = t.length := by
  induction t using FreeMagma.rec with
  | of i => simp [weight, FreeMagma.length]
  | mul a b ih ih' => simp [weight, FreeMagma.length, ih, ih']

/-- The ordinary Dynkin identity: a degree-`n` Lie word is multiplied by `n`. -/
theorem dynkin (f : X → L) (t : FreeMagma X) :
    map (R := R) f f (expand t) = t.length • eval f t := by
  simpa only [one_smul, weight_one, Nat.cast_smul_eq_nsmul] using
    weighted_dynkin f (fun _ => (1 : R)) t

section Naturality

variable {M : Type*} [LieRing M] [LieAlgebra R M]

theorem wordAction_natural (h : L →ₗ⁅R⁆ M) (f : X → L) (xs : List X) (z : L) :
    h (wordAction (R := R) f xs z) = wordAction (R := R) (h ∘ f) xs (h z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => simp only [wordAction_cons, ih, LieHom.map_lie, Function.comp_apply]

theorem word_natural (h : L →ₗ⁅R⁆ M) (f g : X → L) (xs : List X) :
    h (word (R := R) f g xs) = word (R := R) (h ∘ f) (h ∘ g) xs := by
  cases xs with
  | nil => exact _root_.map_zero h
  | cons i xs => exact wordAction_natural h f xs (g i)

/-- Evaluation commutes with the Dynkin map. -/
theorem map_natural (h : L →ₗ⁅R⁆ M) (f g : X → L)
    (P : MonoidAlgebra R (FreeMonoid X)) :
    h (map f g P) = map (h ∘ f) (h ∘ g) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp [ih, ih']
  | single xs r => simp [word_natural]

end Naturality

/-- The weighted identity extends linearly to spans of words of a fixed weight. -/
theorem weighted_dynkin_on_span (w : X → R) (c : R) (S : Set (FreeMagma X))
    (hS : ∀ t ∈ S, weight w t = c) {P : MonoidAlgebra R (FreeMonoid X)}
    (hP : P ∈ Submodule.span R (expand '' S)) :
    map (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R))
      (fun i => w i • MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) P = c • P := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨t, ht, rfl⟩ := hP
    simpa only [hS t ht] using
      weighted_dynkin (fun i => MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) w t
  | zero => simp
  | add P Q _ _ ih ih' => simp only [_root_.map_add, ih, ih', smul_add]
  | smul r P _ ih =>
    simp only [_root_.map_smul, ih]
    exact smul_comm r c P

theorem generator_mem_span_expand (i : X) :
    MonoidAlgebra.single (FreeMonoid.of i) (1 : R) ∈
      Submodule.span R (Set.range expand) :=
  Submodule.subset_span ⟨FreeMagma.of i, rfl⟩

/-- Linear combinations of Lie words are closed under the associative commutator. -/
theorem lie_mem_span_expand {P Q : MonoidAlgebra R (FreeMonoid X)}
    (hP : P ∈ Submodule.span R (Set.range expand))
    (hQ : Q ∈ Submodule.span R (Set.range expand)) :
    ⁅P, Q⁆ ∈ Submodule.span R (Set.range expand) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨t, rfl⟩ := hP
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨s, rfl⟩ := hQ
      exact Submodule.subset_span ⟨FreeMagma.mul t s, rfl⟩
    | zero => simp
    | add P Q _ _ ih ih' =>
      rw [lie_add]
      exact Submodule.add_mem _ ih ih'
    | smul r P _ ih =>
      rw [lie_smul]
      exact Submodule.smul_mem _ r ih
  | zero => simp
  | add P Q _ _ ih ih' =>
    rw [add_lie]
    exact Submodule.add_mem _ ih ih'
  | smul r P _ ih =>
    rw [smul_lie]
    exact Submodule.smul_mem _ r ih

theorem right_ad_pow_mem_span_expand {P Q : MonoidAlgebra R (FreeMonoid X)}
    (hP : P ∈ Submodule.span R (Set.range expand))
    (hQ : Q ∈ Submodule.span R (Set.range expand)) (n : ℕ) :
    ((-LieAlgebra.ad R _ P) ^ n) Q ∈ Submodule.span R (Set.range expand) := by
  induction n with
  | zero => simpa using hQ
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change -⁅P, ((-LieAlgebra.ad R _ P) ^ n) Q⁆ ∈ _
    rw [lie_skew]
    exact lie_mem_span_expand ih hP

end Dynkin

end

end DimTor.Lie.pTor
