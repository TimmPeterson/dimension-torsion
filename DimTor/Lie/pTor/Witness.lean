import DimTor.Lie.pTor.WedgeLift
import DimTor.Lie.pTor.Seed.Character
import DimTor.Lie.pTor.CompressedPresentation

/-!
# The explicit prime-degree candidate in the compressed presentation

Replace every wedge in the root expression by its integral Lie lift.
The old contexts stay in the top block. This file constructs the candidate
and verifies its homogeneous degree; its dimension membership and detection
are separate obligations.
-/

namespace DimTor.Lie.pTor.Witness

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Seed.RankThree

abbrev Block (n : ℕ) := Option (Fin (width n))

abbrev Letter (n : ℕ) := CompressedPresentation.Generator (Fin 3) (width n)

def oldLetter {n : ℕ} (b : Block n) (i : Fin 3) : Letter n := .inl (b, i)

def context (n : ℕ) (b : Block n) : Fin n → Fin 3 :=
  Classical.choose (WedgeLift.exists_context_enumeration
    (family n b).context n (family_context_degree n b))

theorem context_spec (n : ℕ) (b : Block n) :
    (∏ i : Fin n, MvPolynomial.X (context n b i)) =
      MvPolynomial.monomial (family n b).context (1 : ℤ) :=
  Classical.choose_spec (WedgeLift.exists_context_enumeration
    (family n b).context n (family_context_degree n b))

/-- A single weighted wedge lift with independently chosen blocks for its two
bracket inputs and a top-block symmetric context. -/
def term (n : ℕ) (hp : (n + 2).Prime) (b l r : Block n) : FreeLieAlgebra ℤ (Letter n) :=
  (family n b).coefficient • WedgeLift.lift hp
    (oldLetter l (family n b).left) (oldLetter r (family n b).right)
    (fun i => oldLetter none (context n b i))

theorem term_degree (n : ℕ) (hp : (n + 2).Prime) (b l r : Block n) :
    term n hp b l r ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma (Letter n) | t.length = n + 2}) :=
  Submodule.smul_mem _ _ (WedgeLift.lift_degree hp _ _ _)

/-- The integral Lie polynomial corresponding to the root expression `H`. -/
def freeWitness (n : ℕ) (hp : (n + 2).Prime) : FreeLieAlgebra ℤ (Letter n) :=
  ((n + 2 : ℤ) ^ (4 * width n + 1)) • term n hp none none none +
    ∑ r : Fin (width n),
      (((n + 2 : ℤ) ^ (4 * width n + 1 - 2 * RootTable.depth r)) •
        term n hp (some r) (some r) (some r) -
      ((n + 2 : ℤ) ^ (4 * width n + 1 - RootTable.depth r)) •
        (term n hp (some r) (some r) none + term n hp (some r) none (some r)))

theorem freeWitness_degree (n : ℕ) (hp : (n + 2).Prime) :
    freeWitness n hp ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma (Letter n) | t.length = n + 2}) := by
  unfold freeWitness
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (term_degree n hp _ _ _)
  · apply Submodule.sum_mem
    intro r _
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (term_degree n hp _ _ _)
    · exact Submodule.smul_mem _ _
        (Submodule.add_mem _ (term_degree n hp _ _ _) (term_degree n hp _ _ _))

abbrev Example (n : ℕ) := CompressedPresentation.Ring (n + 2) (family n)

def element (n : ℕ) (hp : (n + 2).Prime) : Example n :=
  CompressedPresentation.quotientMap (n + 2) (family n) (freeWitness n hp)

theorem lowerCentralSeries_eq_bot (n : ℕ) :
    LieModule.lowerCentralSeries ℤ (Example n) (Example n) (n + 2 + 1) = ⊥ :=
  CompressedPresentation.lowerCentralSeries_eq_bot (n + 2) (family n)

end

end DimTor.Lie.pTor.Witness
