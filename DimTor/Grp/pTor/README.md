# Prime torsion in group dimension factors

`Theorem.lean` proves:

```lean
theorem exists_prime_order_dimensionFactor (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G),
      ∃ z : dimensionFactor ℤ G (p + 2), orderOf z = p
```

The global definitions in `../Definitions.lean` use Mathlib's group ring,
augmentation kernel, subgroup kernel, lower central series, and quotient group.
Mathlib indexes the lower central series from zero: its term `p + 1` is
the usual `γ_(p+2)`.

The proof follows the transfer construction in [the paper](../../../paper/Grp/pTor/pTor-Grp.pdf), with
the following choices. Only the stated existence theorem is required; the
construction does not assert that the resulting group is finite or finitely
generated.

## The Lie input and the Magnus group

Write `p = n + 2`. The existing Lie example `Witness.Example n` supplies a
homogeneous degree-`p` polynomial, a marked tensor identity, and a character
detecting an element of additive order `p`. `SeedPolynomial.lean` and
`SeedCharacter.lean` express these data using an old alphabet indexed by
all elements of the additive group of the Lie example. The marked alphabet
contains its second lower-central term.

`TruncatedAlgebra.lean`, `Magnus.lean`, and `MagnusModel.lean` realize a free
group inside the units of the integral associative word algebra truncated
above degree `p`. The base group is the quotient by the kernel of this
representation, so its representation is injective by construction. Algebra
substitution descends every free-group automorphism to the base group.
No PBW or Hall-basis theorem is needed.

`TopDegree.lean` and `ScaledLift.lean` lift the homogeneous Lie polynomial
to a group word in `γ_p`, whose Magnus difference from one is exactly the
associative expansion of that polynomial.

## The triangular transfer presentation

Let `M = p^(4 * Seed.RankThree.width n + 2)`, the modulus of the original
Lie character. Choose the even scale `e = 2 * scaleParameter n` so that
`e = M` at `p = 2` and `e = 2M` at odd primes. Thus its `p`-adic valuation
equals that of `M` in every case.

For each marked element `b`, the presentation uses the old word `x_b^(e²)`.
For every old input `a`, it also uses the auxiliary word `x_a^(e³)`.
For each pair `(a,b)`, it uses the palindrome on
`[x_(a+b), x_a⁻¹, x_b⁻¹]`, raised to `e⁴/2`.

`Presentation.lean` forms a semidirect product with an infinite cyclic group.
Its triangular automorphism fixes the old letters, sends each marked or
auxiliary letter to itself times its old word, and uses two additional
letters for each additive relation. Consequently the marked and auxiliary
words lie in `γ₂`, and the relation words lie in `γ₃`.

The old top-degree word is central in this semidirect product. The cyclic
action fixes it, and the base has nilpotency class at most `p`.

## Integral dimension membership

Let `I` denote the augmentation ideal of the integral group ring and
`X_a = x_a - 1`. `TransferPresentation.lean` proves:

* `e² X_b ∈ I²` for marked inputs;
* `e³ X_a ∈ I²` for every input;
* `e⁴ (X_(a+b) - X_a - X_b) ∈ I³` for additive relations.

The palindromic relation and the auxiliary cubes give the third statement
integrally, including at the prime two. `ScaledTensorEvaluation.lean` and
`TransferTensor.lean` turn the marked tensor identity into membership in
`I^(p+2)`. `ScaledLeadingTerm.lean` controls the error between the Lie
polynomial and its group lift. `SeedDimension.exists_dimension_lift`
therefore puts the `e⁴`th power of the central group word in `D_(p+2)`.

## Detection modulo the lower central subgroup

`WeightedWords.lean` constructs a normal filtration from bracketed words
in conjugates of weighted inputs. `PresentationWeights.lean` places
`γ_(p+2)` in its term of weight `p + 2`. The weights are one for ordinary
base letters, two for terminal chain letters and marked words, and three
for relation words.

Erasing the extra letters retracts the base to the old Magnus group.
`TriangularOrbits.lean` controls the images of all cyclic-action orbits;
`PresentationRetraction.lean` also handles conjugation by the whole
semidirect product.

The integer character in `SeedCharacterLift.lean` is obtained by lifting
each word value of the original modular character to an integer and then
extending linearly. Its degree-`p` component descends to the truncated
algebra. For the Lie seed value `δ`, it satisfies

```text
M^5 divides k * e^4 * δ  if and only if  p divides k.
```

`ScalarCongruence.lean` tracks powers of `M` modulo top-degree errors.
Those errors vanish inside a commutator. The marked, auxiliary, and
relation words contribute scalar exponents two, three, and four,
respectively. Below degree `p`, binomial coefficients retain the required
prime-power divisibility. At `p = 2`, the relation word is handled directly
through its linear term.

`WeightedDetection.lean` separates two possibilities. Scalar exponent at
least five is already divisible by `M^5`. For smaller scalar exponents,
weight at least `p + 2` forces length at least `p`. Longer words vanish;
at length `p` the scalar exponent is exactly four and the group word equals
its leading Lie term. The latter evaluates to zero in the original Lie
example, supplying the remaining factor of `M`.

`SeedDetection.lean` applies this criterion to the concrete inputs and
shows that the character of every old word in `γ_(p+2)` is divisible by
`M^5`. `SeedNonvanishing.dimension_lift_index` concludes that a power of
the central dimension witness can lie in `γ_(p+2)` only if its exponent
is divisible by `p`.

## Exact order

`OrderWitness.exists_prime_order_of_central_witness` quotients the group by
the cyclic subgroup generated by the witness's `p`th power. Centrality
makes that subgroup normal. Dimension membership survives the quotient,
and the divisibility condition proves that the witness still has a
nontrivial dimension class. Its class now has order exactly `p`.

`Theorem.lean` packages this construction for an arbitrary prime. All
declarations are included in the root module and checked by:

```sh
lake build
lake env lean scripts/check_axioms.lean
```

The audit allows only `propext`, `Classical.choice`, and `Quot.sound` in
transitive proof dependencies.
