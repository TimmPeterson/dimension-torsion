import DimTor.Lie.pTor.MultilinearEvaluation
import DimTor.Lie.pTor.Seed.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option

/-! # Evaluating the universal lift on an individual wedge with a context -/

namespace DimTor.Lie.pTor.WedgeLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

universe u v

variable {X : Type u} [DecidableEq X]

abbrev Alphabet (n : ℕ) := Option (Option (Fin n))

def inputs {n : ℕ} (x y : X) (f : Fin n → X) : Alphabet n → X
  | none => x
  | some none => y
  | some (some i) => f i

theorem exists_context_enumeration (d : X →₀ ℕ) (n : ℕ)
    (hd : d.sum (fun _ m => m) = n) :
    ∃ f : Fin n → X, (∏ i : Fin n, MvPolynomial.X (f i)) =
      MvPolynomial.monomial d (1 : ℤ) := by
  let l := d.toMultiset.toList
  have hl : l.length = n := by
    simpa only [l, Multiset.length_toList, Finsupp.card_toMultiset, id_eq] using hd
  rw [← hl]
  refine ⟨l.get, ?_⟩
  rw [← Fin.prod_ofFn]
  change (List.ofFn ((MvPolynomial.X : X → MvPolynomial X ℤ) ∘ l.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get, HeadTail.prod_X_eq_monomial]
  simp [l]

theorem monomial_finset (s : Finset X) :
    MvPolynomial.monomial s.val.toFinsupp (1 : ℤ) = ∏ i ∈ s, MvPolynomial.X i := by
  have h := (HeadTail.prod_X_eq_monomial (R := ℤ) s.val.toList).symm
  simpa only [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList] using h

theorem rename_monomial_finset {Y : Type v} (f : X → Y) (s : Finset X) :
    MvPolynomial.rename f (MvPolynomial.monomial s.val.toFinsupp (1 : ℤ)) =
      ∏ i ∈ s, MvPolynomial.X (f i) := by
  rw [monomial_finset, map_prod]
  simp only [MvPolynomial.rename_X]

theorem erase_none {Y : Type*} [Fintype Y] [DecidableEq Y] :
    (Finset.univ : Finset (Option Y)).erase none = Finset.univ.map Function.Embedding.some := by
  ext i
  cases i <;> simp

omit [DecidableEq X] in
theorem first_context {n : ℕ} (x y : X) (f : Fin n → X) :
    MvPolynomial.rename (inputs x y f)
      (MvPolynomial.monomial (Finset.univ.erase (none : Alphabet n)).val.toFinsupp (1 : ℤ)) =
        MvPolynomial.X y * ∏ i : Fin n, MvPolynomial.X (f i) := by
  rw [rename_monomial_finset, erase_none, Finset.prod_map, Fintype.prod_option]
  rfl

omit [DecidableEq X] in
theorem second_context {n : ℕ} (x y : X) (f : Fin n → X) :
    MvPolynomial.rename (inputs x y f)
      (MvPolynomial.monomial (Finset.univ.erase (some none : Alphabet n)).val.toFinsupp (1 : ℤ)) =
        MvPolynomial.X x * ∏ i : Fin n, MvPolynomial.X (f i) := by
  have hs : (Finset.univ : Finset (Alphabet n)).erase (some none) =
      insert none ((Finset.univ : Finset (Fin n)).map
        (Function.Embedding.some.trans Function.Embedding.some)) := by
    ext i
    rcases i with _ | (_ | i) <;> simp
  rw [rename_monomial_finset, hs, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

theorem renamed_projection {Y : Type v} [DecidableEq Y] [Fintype Y]
    (P : MonoidAlgebra ℤ (FreeMonoid Y)) (a b : Y) (hab : a ≠ b) (r : ℤ)
    (hP : ∀ i : Y, HeadTail.map i P =
      MvPolynomial.monomial (Finset.univ.erase i).val.toFinsupp
        (r * ((if i = a then 1 else 0) - (if i = b then 1 else 0))))
    (f : Y → X) (c : X) :
    HeadTail.map c (associativeEval (fun i =>
      MonoidAlgebra.single (FreeMonoid.of (f i)) (1 : ℤ)) P) =
      (if f a = c then MvPolynomial.rename f
        (MvPolynomial.monomial (Finset.univ.erase a).val.toFinsupp r) else 0) -
      (if f b = c then MvPolynomial.rename f
        (MvPolynomial.monomial (Finset.univ.erase b).val.toFinsupp r) else 0) := by
  rw [HeadTail.map_rename]
  have hterm (i : Y) :
      (if f i = c then MvPolynomial.rename f (HeadTail.map i P) else 0) =
        (if i = a then (if f a = c then MvPolynomial.rename f
          (MvPolynomial.monomial (Finset.univ.erase a).val.toFinsupp r) else 0) else 0) -
        (if i = b then (if f b = c then MvPolynomial.rename f
          (MvPolynomial.monomial (Finset.univ.erase b).val.toFinsupp r) else 0) else 0) := by
    by_cases hia : i = a
    · subst i
      simp [hP, hab]
    · by_cases hib : i = b
      · subst i
        by_cases hbc : f b = c <;> simp [hP, Ne.symm hab, hbc]
      · simp [hP, hia, hib]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp

/-- A repeated-letter specialization retains the precise wedge image. -/
theorem exists_lift {p : ℕ} (hp : p.Prime) (x y : X) (f : Fin (p - 2) → X) :
    let ι := FreeLieAlgebra.lift ℤ
      (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
    ∃ z : FreeLieAlgebra ℤ X,
      z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
        {t : FreeMagma X | t.length = p}) ∧
      ι z = associativeEval (fun i => MonoidAlgebra.single
        (FreeMonoid.of (inputs x y f i)) (1 : ℤ))
        (primeTensor p (none : Alphabet (p - 2)) - primeTensor p (some none : Alphabet (p - 2))) ∧
      ∀ c : X, HeadTail.map c (ι z) = ((p - 2).factorial : ℤ) •
        Seed.bracketRow x y (∏ i : Fin (p - 2), MvPolynomial.X (f i)) c := by
  intro ι
  have hcard : Fintype.card (Alphabet (p - 2)) = p := by
    simp only [Alphabet, Fintype.card_option, Fintype.card_fin]
    have h := hp.two_le
    omega
  obtain ⟨z, hz, hpoly, hproj⟩ := exists_primeTensor_difference_lift hp hcard
    (none : Alphabet (p - 2)) (some none)
  let σ := inputs x y f
  let z' := FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℤ ∘ σ) z
  have hdegree : z ∈ Submodule.span ℤ
      (Dynkin.eval (FreeLieAlgebra.of ℤ) '' {t : FreeMagma (Alphabet (p - 2)) | t.length = p}) := by
    apply Submodule.span_mono (Set.image_mono ?_) hz
    intro t ht
    change t.length = p
    rw [← Dynkin.card_weight_singleton t, ht]
    exact hcard
  have he : ι z' = associativeEval (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : ℤ))
      (FreeLieAlgebra.lift ℤ (fun i : Alphabet (p - 2) =>
        MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) z) := by
    rw [associativeEval_lift]
    have hh : ι.comp (FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℤ ∘ σ)) =
        FreeLieAlgebra.lift ℤ (fun i => MonoidAlgebra.single (FreeMonoid.of (σ i)) (1 : ℤ)) := by
      apply FreeLieAlgebra.hom_ext
      intro i
      simp [ι]
    exact DFunLike.congr_fun hh z
  refine ⟨z', Dynkin.rename_mem_homogeneous_span σ p hdegree, ?_, ?_⟩
  · rw [he, hpoly]
  · intro c
    rw [he, renamed_projection _ _ _ (by simp) _ hproj]
    have hm (d : Alphabet (p - 2) →₀ ℕ) :
        MvPolynomial.monomial d ((p - 2).factorial : ℤ) =
          ((p - 2).factorial : ℤ) • MvPolynomial.monomial d (1 : ℤ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    simp only [hm, map_smul]
    rw [first_context, second_context]
    simp only [σ, inputs, Seed.bracketRow_apply, smul_sub, smul_ite, smul_zero]
    simp only [eq_comm]

/-- Fix one of the integral lifts, retaining its verified universal properties. -/
def lift {p : ℕ} (hp : p.Prime) (x y : X) (f : Fin (p - 2) → X) : FreeLieAlgebra ℤ X :=
  Classical.choose (exists_lift hp x y f)

theorem lift_degree {p : ℕ} (hp : p.Prime) (x y : X) (f : Fin (p - 2) → X) :
    lift hp x y f ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma X | t.length = p}) :=
  (Classical.choose_spec (exists_lift hp x y f)).1

theorem lift_associative {p : ℕ} (hp : p.Prime) (x y : X) (f : Fin (p - 2) → X) :
    FreeLieAlgebra.lift ℤ (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
      (lift hp x y f) =
        associativeEval (fun i => MonoidAlgebra.single
          (FreeMonoid.of (inputs x y f i)) (1 : ℤ))
          (primeTensor p (none : Alphabet (p - 2)) - primeTensor p (some none : Alphabet (p - 2))) :=
  (Classical.choose_spec (exists_lift hp x y f)).2.1

theorem lift_projection {p : ℕ} (hp : p.Prime) (x y : X) (f : Fin (p - 2) → X) (c : X) :
    HeadTail.map c
      (FreeLieAlgebra.lift ℤ (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ))
        (lift hp x y f)) = ((p - 2).factorial : ℤ) •
          Seed.bracketRow x y (∏ i : Fin (p - 2), MvPolynomial.X (f i)) c :=
  (Classical.choose_spec (exists_lift hp x y f)).2.2 c

end

end DimTor.Lie.pTor.WedgeLift
