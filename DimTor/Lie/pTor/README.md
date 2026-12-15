# Prime torsion in Lie dimension factors

For every prime `p`, some Lie ring has an element of additive order `p` in
`dimensionFactor ℤ L (p + 2)`. The complete formalization is
[`exists_prime_order_dimensionFactor`](Theorem.lean). Its statement uses
Mathlib's `LieRing` and `addOrderOf`, together with the dimension-factor
definition in `../Definitions.lean`; it has no extra hypotheses.

The references are [Derived marked Lie–tensor defects](../../../paper/Lie/pTor/pTor-Lie.pdf),
especially Sections 7 and 8, and [Prime torsion from abelian pairs](../../../paper/Lie/pTor/p_tor_in_Kp2.pdf).
The construction below uses their finite abelian
presentation and detecting character. It avoids the general derived-functor
realization, and replaces the prime comparison with an explicit polynomial lift.
Lean verifies the integral universal lift, the rank-three seed, explicit root
characters, and the compressed Lie presentation. The concrete Lie element
lies in `D_(p+2)` and is killed by `p`, by its tensor expression with two marked
inputs. A character on the actual Lie quotient detects its nonzero value,
giving exact additive order `p` in the required dimension factor.

## An elementary replacement for prime comparison

Use `p` distinct symbols. Let `F_i` be the sum of all left-normed commutators
whose first symbol is `i`, with the other symbols in all orders. Let `S` be
the sum of all associative words in the symbols. A word in which `i` is in
position `k + 1` has coefficient `(-1)^k * choose (p - 1) k` in `F_i`.
These coefficients are all congruent to `1` modulo `p`. Thus

    A_i = (F_i - S) / p

is an integral associative polynomial. It is symmetric in all symbols other
than `i`. Consequently this is a natural multilinear map from
`C ⊗ Sym^(p-1) C` to `C^⊗p`, preserving the number of marked inputs.

For distinct symbols `a,b`, the polynomial `A_a - A_b` is a Lie polynomial.
Here is a construction requiring no integral PBW theorem. The weighted
Dynkin map with weight `1` on `a` and `0` elsewhere sends a word starting
with `a` to its left-normed bracket, and all other words to zero. It acts
as the identity on multilinear Lie polynomials containing `a` once.
Apply it to `A_a - A_b`. The resulting explicit Lie polynomial is

    Φ(a,b;c₁,...,cₚ₋₂)
      = Σ_{σ} t(position_σ(b)) [a,σ(b,c₁,...,cₚ₋₂)],
    t(k) = (1 - (-1)^k * choose (p - 1) k) / p.

Positions here are numbered from `1` in the tail, and `σ` ranges over
all permutations of that tail. Applying the weighted Dynkin identity to
`p(A_a-A_b) = F_a-F_b` proves `p Φ = F_a-F_b` in the free Lie ring.
After associative expansion, cancellation of `p` in the free associative
algebra proves `ι(Φ) = A_a-A_b`. This is a polynomial identity, hence can
be evaluated in Lie rings with torsion as well. Cancellation is used only
in the universal free associative algebra, never in the eventual Lie ring.

Let `q` distinguish the first associative letter and symmetrize the tail.
Directly summing the coefficients gives

    q(A_i) = (p-2)! (i ⊗ product(other symbols) - D(product(all symbols))),
    q(ι(Φ(a,b;g))) = (p-2)! (a ⊗ b g - b ⊗ a g).

The second formula is the only comparison needed. Since `(p-2)!` is prime
to `p`, a detecting character for the metabelian class also detects its
explicit lift. This argument includes `p=2`.

## Constructing and detecting the witness

1. Use the rank-three seed of Lemma 7.1, splitting the two wedge summands
   of each `C_a` into separate pairs. This gives `3p-3` terms, each a
   single wedge with a monomial context. Its signed trace is `p²-1`;
   its contraction is divisible by `p`.
2. Take the distinct depths `1,...,3p-4`, `κ=3p-4`, and `t=3κ+1`.
   Use the finite abelian presentation (24)-(25), the wedge expression
   `H` in (26), and the character in (27). Check all root relations,
   column periods, and top relations. The character takes `∂H` to
   `p^(t+κ) (p²-1)` modulo `p^(t+κ+1)`.
3. Replace each wedge term in `H` by `Φ`, producing a sum `w` of ordinary
   length-`p` Lie words. Its associative expansion is `A(∂H)` and its
   metabelian image is `(p-2)! ∂H`.
4. Use the presentation of Section 8. For simplicity, give every generator
   of the free presentation module `P` of `B` a symbol `v_j`, add `v₀`,
   and represent it by `[v₀,v_j]`. These commutators are a split family
   in the exterior square; the coefficient of `v₀ v_j` is an explicit
   retraction in the tensor square. Impose the additive relations of `B`,
   the relations `d_i x_i = [v₀,v_αᵢ]`, and `γ_(p+2)=0`.
5. Since `∂H` is a tensor expression with two marked inputs, and each
   marked input is represented by a bracket, `w` has augmentation
   degree at least `p+2`. The ordinary Dynkin identity sends its tensor
   expression to `p w`; two marked inputs give bracket length at least
   `p+2`, so `p w=0` in the presented ring.
6. Extend the root-lifting character to the presentation as in Section 8:
   use its zero-marked part on degree-`p` old words and its one-marked
   part on the degree-`p+1` associative pattern `v₀ v_j F^(p-1)`.
   Verify that it kills the whole relation ideal, including brackets
   of defining relations, not just the displayed relations. Its value
   on `w` is `(p-2)! p^(t+κ) (p²-1)`, which is nonzero.
7. The nonzero element `w` killed by `p` has exact additive order `p`.
   Convert it to the dimension-factor statement in `Theorem.lean`.

No theorem about all derived defects, no functorial realization, and no
general prime-comparison isomorphism is required for this route.

The equality used in step 5 is in the tensor algebra of the additive module,
before passing to the universal enveloping algebra. `TensorDynkin.lean` proves
that Dynkin projection respects its additive relations. An equality only in
the enveloping algebra would not suffice for the multiple-by-degree argument.

The roots of the character are explicit. Write `q₀,qᵣ,qₐ` for the probes
on the collapsed bracket column. The target is `ℤ/p^(4κ+2)`. On all-top
columns the values on `αT, αᵣ, ρᵣ` are respectively
`p^t q₀`, `p^(t-r) qᵣ`, and `p^(κ+r)(qᵣ-q₀)`.
On a column with one lower input of depth `a`, they are `p^(t+a) qₐ`,
`p^t qᵣ` if `a=r` (zero otherwise), and `-p^(κ+a+r) qₐ` if `a<r`
(zero otherwise). On a column with two inputs of the same lower block,
they are `p^(t+2a) qₐ`, zero, and `-p^(κ+2a+r) qₐ`. Other columns
give zero. `RootTable.lean` verifies the mixed relations, generator and
column periods, and top relations. These formulas replace the existential
root calculation in the reference.

## Module guide

The project is pinned to Lean and Mathlib `v4.29.0`. The package cache was
copied into this project's `.lake/packages` from the sibling `../lie`
project. The source imports only Mathlib, not `LieRings`.

The compiled modules establish the following results:

- `Definitions.lean`: the augmentation ideal, dimension subring, dimension
  factor, and lower-central inclusion.
- `DimensionWitness.lean`: a nonzero coset killed by a prime has precisely
  that additive order.
- `Dynkin.lean`: the weighted and ordinary Dynkin identities over an arbitrary
  commutative ring, naturality, and closure of the span of Lie words.
- `PrimeCoefficients.lean`: integral divisibility of the coefficients above
  and coprimality of the eventual scalar `(p-2)!` with `p`.
- `AdjointExpansion.lean`: the integral binomial adjoint expansion and its
  difference from the unsigned sum as an explicit multiple of `p`.
- `Multidegree.lean`: multidegree support and projection of the span of Lie
  words onto the span of words in that multidegree.
- `Homogeneous.lean`: Dynkin projection preserves the multidegree in the free
  Lie algebra itself; the ordinary Dynkin identity holds on its homogeneous span.
- `IntegralLift.lean`: coefficientwise division of a homogeneous Lie
  polynomial when some letter occurs exactly once, retaining its homogeneous
  free Lie lift without invoking PBW.
- `WordEuler.lean`: the noncommutative product and power rules for counting
  one letter, and its scalar action on a fixed multidegree.
- `PrimeLift.lean`: `prime_symmetrized_lie_lift`, an integral free Lie lift
  of the difference of the projected symmetrized commutators divided by `p`,
  with its multidegree membership.
- `HeadTail.lean`: the first-letter/symmetric-tail projection, its product
  formula, its interaction with multidegree projection, and factorial
  coefficients of squarefree monomials.
- `PolarizedProjection.lean`: `prime_symmetrized_lie_lift_with_projection`
  gives the exact scalar `(p-2)!` in the metabelian image, for an alphabet
  of cardinality `p`, including `p=2`.
- `Substitution.lean`: relabeling and identifying letters, the effect on
  first-letter components, compatibility of injective relabeling with
  multidegree projection, and preservation of homogeneous Lie degree.
- `SymmetricLift.lean`: the explicit integral polynomial `primeTensor`, its
  symmetry under permutations of the nondistinguished letters, and
  homogeneous Lie lifts of its differences with the exact factorial image.
- `MultilinearEvaluation.lean`: evaluation of squarefree associative
  polynomials as Mathlib multilinear maps; `primeTensorEvaluation` applies
  the symmetric polynomial to any abelian group.
- `FilteredWords.lean`: lower-central bracket bounds and augmentation bounds
  for words whose inputs have prescribed filtration weights.
- `TensorDynkin.lean`: the ordinary Dynkin map factors through the tensor
  algebra of the additive module, so it respects additive relations even
  in a Lie ring with torsion.
- `TensorWitness.lean`: a homogeneous degree-`p` Lie polynomial with a tensor
  expression of filtration weight at least `n` lies in `D_n`, and its
  multiple by `p` lies in `γ_n`. A separate nonvanishing proof then gives
  an element of order `p` in the dimension factor. The symmetric tensor
  evaluation preserves the sum of all input filtration weights.
- `Seed/Basic.lean`, `Seed/RankThree.lean`, and `Seed/Signed.lean`: the split
  rank-three seed, its exact contraction, and its signed trace.
- `RootTable.lean` and `RootPresentation.lean`: explicit roots and a linear
  character on the additive quotient after checking every defining relation.
- `Seed/Character.lean`: supplies that character from the concrete rank-three
  seed, with successive distinct depths for the lower terms.
- `DetectionScalar.lean`: `(p-2)! p^k (p²-1)` is nonzero modulo `p^(k+1)`.
- `RootTensorIdentity.lean`: the lower wedge summands rewrite as terms with
  two marked inputs and a remainder to be cancelled by the top relations.
- `CompressedPresentation.lean`: the actual Lie quotient, the root relations,
  the map from the additive root group into brackets, and `γ_(p+2)=0`.
- `IdealCharacters.lean`: a linear character killing all generator-bracket
  contexts of defining relations kills their whole Lie ideal.
- `WedgeLift.lean`: specializes the universal lift to repeated letters and
  verifies its exact associative expansion and factorial wedge projection.
- `Witness.lean`: constructs the candidate in the compressed Lie ring and
  proves that its free Lie representative is homogeneous of degree `p`.
- `SymmetricTail.lean`: the tensor evaluation depends only on the tail
  multiset and extends linearly to its context polynomial; its bilinear
  evaluation agrees with the associative expansion of the wedge lift.
- `PolynomialRelations.lean`: bilinear polynomial pairings respect relations
  in every monomial coefficient.
- `WitnessTensor.lean`: the top remainders cancel by the actual presentation
  relations, leaving an explicit tensor sum with two marked inputs per term.
- `WitnessDimension.lean`: `element_dimension_and_multiple` proves that the
  concrete element belongs to `D_(p+2)` and is killed by `p`.
- `BlockPatterns.lean`: linearly selects the contributing lower-block
  multisets and verifies the old-root identities and column periods.
- `WordCharacters.lean`: linear characters of associative expansions,
  preservation of input multisets, and vanishing on sufficiently deep
  lower-central terms.
- `PrefixCharacters.lean`: characters supported on old words and on the
  prefix `v₀ v_j`, including arbitrary generator-bracket contexts.
- `CompressionDescent.lean`: the resulting character kills the entire
  compressed presentation ideal once its column identities are verified.
- `HeadTailAction.lean`: the symmetric-tail row of successive brackets and
  its behavior under collapsing coordinates.
- `DetectorColumns.lean` and `DetectorOld.lean`: verify these hypotheses for
  the explicit root table and construct `Detector.character` on the actual
  Lie quotient.
- `WedgeNaturality.lean`: input-multiset support and naturality of the
  associative expansion of the integral wedge lift.
- `WitnessDetection.lean` and `WitnessNonzero.lean`: the character takes
  `Witness.element` to `(p-2)! p^(4κ+1) (p²-1)` modulo `p^(4κ+2)`;
  this proves that the element is nonzero.
- `Theorem.lean`: combines dimension membership, prime annihilation, and
  nonvanishing to obtain the stated existence theorem for every prime.

The universal-lift proof uses `U = Σ_i x_i` and projects `ad_right(U)^(p-1)(x_a)` to
the desired multidegree. The Euler power rule makes the projected unsigned
sum independent of the distinguished letter. The binomial expansion proves
divisibility, and the weighted Dynkin result supplies the Lie lift.

`primeTensor p a` is the coefficientwise integral quotient of the projected
`F_a - U^p`. Its permutation law and squarefree support provide the symmetric
multilinear evaluation used on an arbitrary abelian group. The theorem
`exists_primeTensor_difference_lift` combines the exact associative difference,
homogeneity, and factorial first-letter image in one statement.

The descent checks all brackets of every defining relation. Old-only
contexts use the explicit root identity. Contexts containing auxiliary
generators vanish by their auxiliary degree or the period of an old input.
Words beyond degree `p+1` vanish, so the character also kills `γ_(p+2)`.
Thus the nonzero scalar detects the element in the Lie quotient itself.

Only completed proofs are stored as Lean declarations. Run
`lake env lean scripts/check_axioms.lean` after `lake build` to check every
project declaration's transitive axiom dependencies against exactly the
three allowed standard axioms.

`scripts/audit_lie_lift.py` checks the universal associative identities
in degrees 2, 3, 5 and 7 by exact integer computation. This is a development
check, not a Lean proof or evidence for the full existence theorem.
