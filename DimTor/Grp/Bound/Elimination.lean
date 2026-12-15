import DimTor.Lie.nTor.WordDerivation
import DimTor.Grp.pTor.Magnus

/-!
# Integral elimination of a letter

After removing `a`, replace each other letter `b` by the list of iterated
brackets `ad(a)^i b`. Their associative expansions admit an integral left
inverse. Indeed, let `b` act by left multiplication by the new letter `b₀`,
and let `a` act by the derivation taking `bᵢ` to `bᵢ₊₁`. Then the bracket
`ad(a)^i b` acts by left multiplication by `bᵢ`. We keep the indices
`0, …, d`, which suffice for computations through degree `d`.
-/

namespace DimTor.Grp.Bound

noncomputable section

open DimTor.Lie.pTor
open WordCharacters (generator)

abbrev TensorWords (X : Type*) := WordCharacters.Algebra ℤ X

/-- A family of bracket words equipped with an integral coordinate map. -/
structure Family (X Y : Type*) where
  tree : Y → FreeMagma X
  read : TensorWords X →ₗ[ℤ] TensorWords Y
  read_one : read 1 = 1
  read_mul : ∀ y P, read (Dynkin.expand (tree y) * P) = generator y * read P

namespace Family

variable {X Y : Type*}

def initial (X : Type*) : Family X X where
  tree := FreeMagma.of
  read := LinearMap.id
  read_one := rfl
  read_mul _ _ := rfl

variable (B : Family X Y)

def weight (y : Y) := (B.tree y).length

theorem weight_pos (y : Y) : 0 < B.weight y := (B.tree y).length_pos

theorem read_tree (y : Y) : B.read (Dynkin.expand (B.tree y)) = generator y := by
  simpa only [mul_one, B.read_one] using B.read_mul y 1

/-- Indexing alphabet after one elimination. -/
abbrev Rest (a : Y) (d : ℕ) := {y : Y // y ≠ a} × Fin (d + 1)

def iter (a b : Y) : ℕ → FreeMagma X
  | 0 => B.tree b
  | i + 1 => .mul (B.tree a) (iter a b i)

theorem iter_length (a b : Y) (i : ℕ) :
    (B.iter a b i).length = i * B.weight a + B.weight b := by
  induction i with
  | zero => simp [iter, weight]
  | succ i ih =>
    rw [iter, FreeMagma.length, ih, Nat.succ_mul]
    unfold weight
    omega

variable (a : Y) (d : ℕ)

private def shift (j : Rest a d) : TensorWords (Rest a d) :=
  if h : j.2.val < d then generator (j.1, ⟨j.2.val + 1, by omega⟩) else 0

private def action (y : Y) : Module.End ℤ (TensorWords (Rest a d)) := by
  classical
  exact if h : y = a then DimTor.Lie.nTor.WordDerivation.map (shift a d)
    else LinearMap.mulLeft ℤ (generator (⟨y, h⟩, 0))

private def act : TensorWords X →ₗ[ℤ] Module.End ℤ (TensorWords (Rest a d)) :=
  (associativeEval (R := ℤ) (action a d)).toLinearMap.comp B.read

private theorem act_letter (y : Y) (P : TensorWords X) (v : TensorWords (Rest a d)) :
    B.act a d (Dynkin.expand (B.tree y) * P) v = action a d y (B.act a d P v) := by
  have he : associativeEval (R := ℤ) (action a d) (generator y) = action a d y := by
    simp [generator]
  change associativeEval (R := ℤ) (action a d) (B.read _) v =
    action a d y (associativeEval (R := ℤ) (action a d) (B.read P) v)
  rw [B.read_mul, _root_.map_mul, he, Module.End.mul_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem act_iter (b : {y : Y // y ≠ a}) (i : ℕ) (hi : i < d + 1)
    (P : TensorWords X) (v : TensorWords (Rest a d)) :
    B.act a d (Dynkin.expand (B.iter a b i) * P) v =
      generator (b, (⟨i, hi⟩ : Fin (d + 1))) * B.act a d P v := by
  classical
  induction i generalizing P v with
  | zero =>
    rw [iter, act_letter, action, dif_neg b.property, LinearMap.mulLeft_apply]
    rfl
  | succ i ih =>
    change B.act a d ((Dynkin.expand (R := ℤ) (B.tree a) * Dynkin.expand (R := ℤ) (B.iter a b i) -
      Dynkin.expand (R := ℤ) (B.iter a b i) * Dynkin.expand (R := ℤ) (B.tree a)) * P) v = _
    rw [sub_mul, mul_assoc, mul_assoc, map_sub, LinearMap.sub_apply, act_letter,
      ih (by omega), ih (by omega), act_letter, action, dif_pos rfl,
      DimTor.Lie.nTor.WordDerivation.map_mul (shift a d), add_sub_cancel_right,
      DimTor.Lie.nTor.WordDerivation.map_generator (shift a d)]
    rw [shift, dif_pos (show i < d by omega)]

/-- The remaining letters, with their new integral coordinate map. -/
def eliminate : Family X (Rest a d) where
  tree j := B.iter a j.1 j.2
  read := (LinearMap.applyₗ (R := ℤ) 1).comp (B.act a d)
  read_one := by
    change associativeEval (R := ℤ) (action a d) (B.read 1) 1 = 1
    rw [B.read_one, map_one (associativeEval (R := ℤ) (action a d))]
    rfl
  read_mul j P := B.act_iter a d j.1 j.2 j.2.isLt P 1

theorem eliminate_weight (j : Rest a d) :
    (B.eliminate a d).weight j = j.2.val * B.weight a + B.weight j.1 :=
  B.iter_length a j.1 j.2

theorem eliminate_bound {w : ℕ} (h : ∀ y, w ≤ B.weight y) (j : Rest a d) :
    w ≤ (B.eliminate a d).weight j := by
  rw [eliminate_weight]
  exact (h _).trans (Nat.le_add_left _ _)

/-- Elimination strictly decreases the number of letters of minimum weight. -/
theorem eliminate_lt [Finite Y] {w : ℕ} (h : ∀ y, w ≤ B.weight y) (ha : B.weight a = w) :
    Nat.card {j // (B.eliminate a d).weight j = w} < Nat.card {y // B.weight y = w} := by
  classical
  letI := Fintype.ofFinite Y
  let U := {j // (B.eliminate a d).weight j = w}
  have hz (x : U) : x.val.2.val = 0 := by
    have e := x.property
    rw [eliminate_weight] at e
    have h' := h x.val.1
    have p : x.val.2.val * B.weight a = 0 := by omega
    exact (Nat.mul_eq_zero.mp p).resolve_right (B.weight_pos a).ne'
  let f : U → {y // B.weight y = w} := fun x => ⟨x.val.1, by
    have e := x.property
    rwa [eliminate_weight, hz x, zero_mul, zero_add] at e⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f ?_ (b := ⟨a, ha⟩) ?_
  · intro x y he
    apply Subtype.ext
    apply Prod.ext
    · have hxy := congrArg Subtype.val he
      exact Subtype.ext hxy
    · exact Fin.ext ((hz x).trans (hz y).symm)
  · rintro ⟨x, hx⟩
    exact x.val.1.property (congrArg Subtype.val hx)

end Family

universe u v

/-- Eliminate in increasing order of weight. No well-order on bracket words is needed. -/
theorem elimination_induction {X : Type u} (d : ℕ)
    (M : ∀ Y : Type v, Family X Y → Prop)
    (stop : ∀ (Y : Type v) (B : Family X Y), (∀ y, d < B.weight y) → M Y B)
    (step : ∀ (Y : Type v) (B : Family X Y) (a : Y), B.weight a ≤ d →
      (∀ y, B.weight a ≤ B.weight y) → M _ (B.eliminate a d) → M Y B)
    (Y : Type v) [Finite Y] (B : Family X Y) : M Y B := by
  suffices aux : ∀ (t w : ℕ), d < t + w → ∀ (Z : Type v) [Finite Z] (C : Family X Z),
      (∀ y, w ≤ C.weight y) → M Z C from
    aux d 1 (by omega) Y B B.weight_pos
  intro t
  induction t with
  | zero =>
    intro w hw Z _ C h
    exact stop Z C (fun y => lt_of_lt_of_le (by omega : d < w) (h y))
  | succ t ih =>
    intro w hw Z _ C h
    by_cases hwd : w ≤ d
    · suffices aux' : ∀ k, ∀ (T : Type v) [Finite T] (D : Family X T),
          (∀ y, w ≤ D.weight y) → Nat.card {y // D.weight y = w} ≤ k → M T D from
        aux' _ Z C h le_rfl
      intro k
      induction k using Nat.strong_induction_on with
      | h k hk =>
        intro T _ D hD hcard
        by_cases he : ∃ a, D.weight a = w
        · obtain ⟨a, ha⟩ := he
          apply step T D a (ha ▸ hwd) (by rw [ha]; exact hD)
          exact hk _ (lt_of_lt_of_le (D.eliminate_lt a d hD ha) hcard) _ _
            (D.eliminate_bound a d hD) le_rfl
        · apply ih (w + 1) (by omega) T D
          intro y
          exact Nat.lt_of_le_of_ne (hD y) (fun h => he ⟨y, h.symm⟩)
    · exact stop Z C (fun y => lt_of_lt_of_le (by omega : d < w) (h y))

end

end DimTor.Grp.Bound
