# Arbitrary finite orders in Lie dimension factors

`Theorem.lean` proves `DimTor.Lie.nTor.exists_order_dimensionFactor`: for every
positive natural number `n`, there are a Lie ring `L`, an index `m`, and an element
of additive order exactly `n` in `dimensionFactor ℤ L m`. The positivity condition
is intentional: Mathlib uses additive order zero for infinite-order elements.
All dimension subrings and factors are those in `../Definitions.lean`.

The proof uses Sections 1, 2, 3, and 6 of [the paper](../../../paper/Lie/nTor/nTor-Lie.pdf).
The proof uses its universal Dynkin relation, tuple encoding, and separating
costs. An integral derivation model supplies the chain realization. A coefficient
character proves the required nonvanishing without a PBW theorem or a freeness
claim about a Lie quotient.

## Universal relation and coefficient character

`PermutationWords.lean`, `FirstLetter.lean`, and `UniversalDynkin.lean` establish
the multilinear Dynkin coefficient identity in every degree. The ordered word
has coefficient one in the left-normed bracket `omega`. Pairing coefficients
with inverse permutations shows that the row character of any multilinear Lie
word is `n` times its ordered coefficient.

`TuplePaths.lean` and `TupleRelation.lean` encode this relation by linear tuples.
Each permutation term gets a private last letter and a common tail. Successive
replacements connect that tuple to the original letters. A final row combines
the private letters with the coefficients of `omega`. Multilinearity telescopes
these replacements to give the associative identity needed for the dimension
filtration.

`TupleCharacter.lean` constructs the detecting character from algebra
substitutions: subtracting a substitution that erases a private letter selects
its contribution. The character vanishes on every link tuple and evaluates on
the row by the Dynkin identity. Its value on the original bracket is one.

## Separating costs and derivation chains

`BoundedEncoding.lean`, `SeparatingWeights.lean`, `FiniteTupleCosts.lean`, and
`MultisetTupleCosts.lean` assign positive costs `c(a,j)` to tuple entries. Every
tuple has the same total cost `M`. Any multiset of at most `n` entries whose
cost is `M` consists of exactly one complete tuple. The resulting dimension
index is `m = n + M`; the theorem does not require an optimal index.

`WordDerivation.lean`, `DerivationExtension.lean`, and `ChainDerivation.lean`
construct the integral associative word algebra with chains terminating at
the tuple inputs. The derivation `D` moves along each chain and kills the old
letters. Adjoining `q` makes the right bracket with `q` act by `n D`.
Thus a chain of cost `c` represents `n^c` times its endpoint by a bracket of
length `c + 1`.

`WeightedWords.lean`, `DifferentialWords.lean`, and `ChainWeights.lean` move
derivations onto individual inputs. A word with `r` ordinary inputs and `s`
occurrences of `q` is a sum of differentiated words multiplied by `n^s`.
Projection to the old alphabet retains a chain input only after exactly its
assigned number of shifts.

## Lower central bound and exact order

`WeightedCharacter.lean` and `IntegralModel.lean` prove that the character of
every word of length at least `n + M` is divisible by `n^(M+1)`:

- More than `n` ordinary inputs give words too long for the character.
- With at most `n` inputs, at least `M` derivations occur. More than `M` already
  supply the required power of `n`.
- At exactly `M` derivations, separating costs force a complete tuple. Its
  character contributes the remaining factor `n`.

`WordFiltration.lean` extends this argument to the entire lower central term.
`Presentation.lean` quotients the free Lie ring by the model kernel, that lower
central term, and the ideal of `n^(M+1)` multiples. The character therefore
descends to a map into `ZMod (n^(M+1))`.

`IntegralWitness.lean`, `ScaledProducts.lean`, and `DimensionWitness.lean` show
that `n^M` times the original bracket lies in the `n + M` dimension subring:
the tuple identity expresses it as products of inputs with the required total
augmentation weight. Its character is `n^M` modulo `n^(M+1)`, which has additive
order `n`; multiplication by `n` annihilates the witness. `OrderWitness.lean`
and `Realization.lean` transfer these facts to the dimension factor, and
`Theorem.lean` chooses the finite tuple costs.

The construction also covers `n = 1`. No declaration uses `sorry`, `admit`, or
an additional axiom. The project-wide axiom audit is `scripts/check_axioms.lean`.
