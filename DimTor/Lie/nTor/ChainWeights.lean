import DimTor.Lie.nTor.ChainDerivation
import DimTor.Lie.nTor.DifferentialWords
import DimTor.Lie.nTor.WordLength

/-! # The old-letter projection of differentiated chain generators -/

namespace DimTor.Lie.nTor.ChainDerivation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open pTor pTor.WordCharacters

variable {R : Type*} [CommRing R] {X I : Type*}

def weight (c : I → ℕ) : X ⊕ I → ℕ := Sum.elim (fun _ => 0) c

def endpoint (u : I → Algebra R X) : X ⊕ I → Algebra R X := Sum.elim generator u

/-- Only initial chain letters and old letters are used as Lie generators. -/
def start (c : I → ℕ) : X ⊕ I → Algebra R (Alphabet X I) :=
  Sum.elim (generator ∘ Sum.inl) (fun i => generator (Sum.inr (i, c i - 1)))

theorem projection_input (u : I → Algebra R X) (c : I → ℕ) (hc : ∀ i, 0 < c i)
    (g : X ⊕ I) (s : ℕ) :
    projection (((derivation u).toLinearMap ^ s) (start c g)) =
      if s = weight c g then endpoint u g else 0 := by
  cases g with
  | inl x =>
    cases s with
    | zero => simp [start, weight, endpoint]
    | succ s =>
      rw [pow_succ, Module.End.mul_apply]
      change projection (((derivation u).toLinearMap ^ s)
        (derivation u (generator (Sum.inl x)))) = _
      rw [derivation_generator]
      simp [replacement, weight]
  | inr i =>
    change projection (((derivation u).toLinearMap ^ s)
      (generator (Sum.inr (i, c i - 1)))) = _
    rw [projection_pow_chain, Nat.sub_add_cancel (hc i)]
    rfl

/-- Every surviving derivative has exactly the cost of its endpoint input. -/
theorem projection_words (u : I → Algebra R X) (c : I → ℕ) (hc : ∀ i, 0 < c i)
    {k l : ℕ} {z : Algebra R (Alphabet X I)}
    (hz : z ∈ DifferentialWords.words (derivation u) (start c) k l) :
    projection z ∈ WeightedWords.span (R := R) (endpoint u) (weight c) k l := by
  apply WeightedWords.map_mem projection.toLieHom
    (DifferentialWords.input (derivation u) (start c)) Prod.snd
    (endpoint u) (weight c) ?_ hz
  rintro ⟨g, s⟩
  change projection (((derivation u).toLinearMap ^ s) (start c g)) ∈ _
  rw [projection_input u c hc]
  split_ifs with hs
  · simpa only [hs] using WeightedWords.input_mem (endpoint u) (weight c) g
  · exact Submodule.zero_mem _

theorem weighted_words_length (u : I → Algebra R X) (c : I → ℕ)
    (hu : ∀ i, u i ∈ lengthAtLeast 1) {k l : ℕ} {z : Algebra R X}
    (hz : z ∈ WeightedWords.span (R := R) (endpoint u) (weight c) k l) : z ∈ lengthAtLeast k := by
  have hle : WeightedWords.span (R := R) (endpoint u) (weight c) k l ≤ lengthAtLeast k := by
    rw [WeightedWords.span, Submodule.span_le]
    rintro _ ⟨t, ⟨hlen, _⟩, rfl⟩
    rw [← hlen]
    apply WordLength.eval_mem
    intro g
    cases g with
    | inl x => exact WordLength.generator_mem x
    | inr i => exact hu i
  exact hle hz

end

end DimTor.Lie.nTor.ChainDerivation
