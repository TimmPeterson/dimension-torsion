import DimTor.Lie.nTor.WordDerivation
import DimTor.Lie.pTor.Substitution

/-! # Derivation chains ending at prescribed old-letter polynomials -/

namespace DimTor.Lie.nTor.ChainDerivation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters

variable {R : Type*} [CommRing R] {X I : Type*}

abbrev Alphabet (X I : Type*) := X ⊕ (I × ℕ)

def embed : Algebra R X →ₐ[R] Algebra R (Alphabet X I) :=
  associativeEval (generator ∘ Sum.inl)

def projection : Algebra R (Alphabet X I) →ₐ[R] Algebra R X :=
  associativeEval (Sum.elim generator (fun _ => 0))

@[simp] theorem projection_old (x : X) :
    projection (R := R) (I := I) (generator (Sum.inl x)) = generator x := by
  simp [projection, generator]

@[simp] theorem projection_chain (i : I) (r : ℕ) :
    projection (R := R) (X := X) (generator (Sum.inr (i, r))) = 0 := by
  simp [projection, generator]

theorem projection_embed (P : Algebra R X) :
    projection (I := I) (embed P) = P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih']
  | single xs r =>
    change projection (associativeEval
      (fun x => MonoidAlgebra.single (FreeMonoid.of (Sum.inl x)) (1 : R))
      (MonoidAlgebra.single xs r)) = _
    rw [associativeEval_generators_single]
    simp only [projection, associativeEval_single, FreeMonoid.toList_map, List.map_map,
      Function.comp_def, Sum.elim_inl]
    change r • (xs.toList.map
      (fun x => MonoidAlgebra.single (FreeMonoid.of (id x)) (1 : R))).prod = _
    rw [prod_single_generators id]
    simp only [List.map_id, FreeMonoid.ofList_toList, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]

/-- A chain counts down to its prescribed endpoint, on which the derivation vanishes. -/
def replacement (u : I → Algebra R X) : Alphabet X I → Algebra R (Alphabet X I)
  | Sum.inl _ => 0
  | Sum.inr (i, 0) => embed (u i)
  | Sum.inr (i, r + 1) => generator (Sum.inr (i, r))

def derivation (u : I → Algebra R X) :
    LieDerivation R (Algebra R (Alphabet X I)) (Algebra R (Alphabet X I)) :=
  WordDerivation.lie (replacement u)

@[simp] theorem derivation_generator (u : I → Algebra R X) (x : Alphabet X I) :
    derivation u (generator x) = replacement u x :=
  WordDerivation.map_generator _ _

theorem derivation_mul (u : I → Algebra R X) (P Q : Algebra R (Alphabet X I)) :
    derivation u (P * Q) = derivation u P * Q + P * derivation u Q :=
  WordDerivation.map_mul _ _ _

theorem derivation_old_word (u : I → Algebra R X) (xs : List X) :
    derivation u ((xs.map (fun x => generator (Sum.inl x))).prod) = 0 := by
  induction xs with
  | nil =>
    change WordDerivation.map (replacement u) (MonoidAlgebra.single 1 1) = 0
    simp [WordDerivation.word]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, derivation_mul, derivation_generator,
      replacement, ih, zero_mul, mul_zero, add_zero]

theorem derivation_embed (u : I → Algebra R X) (P : Algebra R X) :
    derivation u (embed P) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q ih ih' => simp only [map_add, ih, ih', add_zero]
  | single xs r =>
    rw [embed, associativeEval_single, map_smul]
    simp only [Function.comp_def]
    rw [derivation_old_word, smul_zero]

theorem pow_embed (u : I → Algebra R X) (P : Algebra R X) (r : ℕ) :
    ((derivation u).toLinearMap ^ r) (embed P) = if r = 0 then embed P else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [pow_succ, Module.End.mul_apply]
    change ((derivation u).toLinearMap ^ r) (derivation u (embed P)) = _
    rw [derivation_embed, map_zero, if_neg (by omega)]

/-- After the assigned number of steps the chain is exactly its endpoint. -/
theorem pow_chain (u : I → Algebra R X) (i : I) (r : ℕ) :
    ((derivation u).toLinearMap ^ (r + 1)) (generator (Sum.inr (i, r))) = embed (u i) := by
  induction r with
  | zero =>
    rw [pow_one]
    exact derivation_generator u (Sum.inr (i, 0))
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply]
    change ((derivation u).toLinearMap ^ (r + 1))
      (derivation u (generator (Sum.inr (i, r + 1)))) = _
    rw [derivation_generator]
    exact ih

/-- The old-letter projection retains precisely the full-length shift of a chain. -/
theorem projection_pow_chain (u : I → Algebra R X) (i : I) (r s : ℕ) :
    projection (((derivation u).toLinearMap ^ s) (generator (Sum.inr (i, r)))) =
      if s = r + 1 then u i else 0 := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Module.End.mul_apply]
    change projection (((derivation u).toLinearMap ^ s)
      (derivation u (generator (Sum.inr (i, r))))) = _
    rw [derivation_generator]
    cases r with
    | zero =>
      change projection (((derivation u).toLinearMap ^ s) (embed (u i))) = _
      rw [pow_embed]
      by_cases hs : s = 0
      · subst s
        exact projection_embed _
      · rw [if_neg hs, map_zero, if_neg (by omega)]
    | succ r =>
      change projection (((derivation u).toLinearMap ^ s) (generator (Sum.inr (i, r)))) = _
      have he : s + 1 = r + 1 + 1 ↔ s = r + 1 := by omega
      simpa only [he] using ih r

end

end DimTor.Lie.nTor.ChainDerivation
