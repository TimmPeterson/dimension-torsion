import DimTor.Lie.pTor.WordCharacters

/-! # Retaining the associative words with a prescribed first letter -/

namespace DimTor.Lie.nTor.FirstLetter

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters

universe u v

variable {R : Type u} [CommRing R] {X : Type v}

/-- Read and remove the prescribed first letter. -/
def projection (a : X) : Algebra R X →ₗ[R] Algebra R X :=
  Finsupp.lcomapDomain (fun xs : FreeMonoid X => FreeMonoid.of a * xs)
    (mul_right_injective _)

@[simp]
theorem projection_apply (a : X) (P : Algebra R X) (xs : FreeMonoid X) :
    projection a P xs = P (FreeMonoid.of a * xs) := rfl

@[simp]
theorem projection_single (a : X) (xs : FreeMonoid X) (r : R) :
    projection a (MonoidAlgebra.single (FreeMonoid.of a * xs) r) =
      MonoidAlgebra.single xs r := by
  classical
  ext ys
  change Finsupp.single (FreeMonoid.of a * xs) r (FreeMonoid.of a * ys) =
    Finsupp.single xs r ys
  simp only [Finsupp.single_apply, (mul_right_injective (FreeMonoid.of a)).eq_iff]

theorem projection_single_other {a i : X} (hi : i ≠ a) (xs : FreeMonoid X) (r : R) :
    projection a (MonoidAlgebra.single (FreeMonoid.of i * xs) r) = 0 := by
  classical
  ext ys
  change Finsupp.single (FreeMonoid.of i * xs) r (FreeMonoid.of a * ys) = 0
  apply Finsupp.single_eq_of_ne
  intro h
  have he := congrArg FreeMonoid.toList h
  exact hi (List.cons.inj he).1.symm

@[simp]
theorem projection_scalar (a : X) (r : R) :
    projection a (MonoidAlgebra.single 1 r) = 0 := by
  classical
  ext xs
  change Finsupp.single 1 r (FreeMonoid.of a * xs) = 0
  apply Finsupp.single_eq_of_ne
  intro h
  have he := congrArg (fun ys : FreeMonoid X => ys.toList.length) h
  simp at he

@[simp]
theorem projection_generator (a : X) : projection (R := R) a (generator a) = 1 := by
  simpa only [mul_one, generator, ← MonoidAlgebra.one_def] using
    projection_single (R := R) a 1 1

theorem projection_generator_mul {a i : X} (hi : i ≠ a) (P : Algebra R X) :
    projection a (generator i * P) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hp hq => simp only [mul_add, map_add, hp, hq, add_zero]
  | single xs r =>
    rw [generator, MonoidAlgebra.single_mul_single, one_mul]
    exact projection_single_other hi xs r

theorem projection_mul_generator {a i : X} (hi : i ≠ a) (P : Algebra R X) :
    projection a (P * generator i) = projection a P * generator i := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hp hq => simp only [add_mul, map_add, hp, hq]
  | single xs r =>
    cases xs using FreeMonoid.casesOn with
    | h0 =>
      rw [generator, MonoidAlgebra.single_mul_single, one_mul, mul_one,
        projection_scalar, zero_mul]
      simpa only [mul_one] using projection_single_other hi 1 r
    | ih j xs =>
      by_cases hj : j = a
      · subst j
        rw [generator, MonoidAlgebra.single_mul_single, mul_one, mul_assoc,
          projection_single, projection_single, MonoidAlgebra.single_mul_single, mul_one]
      · rw [generator, MonoidAlgebra.single_mul_single, mul_one, mul_assoc,
          projection_single_other hj, projection_single_other hj, zero_mul]

theorem projection_lie_generator {a i : X} (hi : i ≠ a) (P : Algebra R X) :
    projection a ⁅P, generator i⁆ = projection a P * generator i := by
  rw [LieRing.of_associative_ring_bracket, map_sub, projection_mul_generator hi,
    projection_generator_mul hi, sub_zero]

/-- If the initial letter does not occur again, exactly one associative word
in the iterated bracket starts with it, and its coefficient is one. -/
theorem projection_wordAction (a : X) (xs : List X) (ha : a ∉ xs) :
    projection a (Dynkin.wordAction (R := R) (generator (R := R)) xs (generator a)) =
      MonoidAlgebra.single (FreeMonoid.ofList xs) 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp only [Dynkin.wordAction_nil, projection_generator]; rfl
  | append_singleton xs i ih =>
    have hax : a ∉ xs := fun h => ha (List.mem_append_left _ h)
    have hi : i ≠ a := by
      intro h
      subst i
      exact ha (List.mem_append_right _ (by simp))
    rw [Dynkin.wordAction_append, LinearMap.comp_apply, Dynkin.wordAction_cons,
      Dynkin.wordAction_nil, projection_lie_generator hi, ih hax]
    rw [generator, MonoidAlgebra.single_mul_single, one_mul]
    rfl

end

end DimTor.Lie.nTor.FirstLetter
