# The exponent of an integral group dimension factor

For every group `G` and every `n ≥ 2`, put `s = n − 2`, `d = n − 1` and
`m = lcm(1, …, s)`. The empty lcm is 1. The two forms of the result in
[Theorems.lean](../../Theorems.lean) are

* `group_dimension_power` — if `x ∈ Dₙ(G)`, then `x^m ∈ γₙ(G)`.
* `group_exponent_bound` — the exponent of `Dₙ(G)/γₙ(G)` divides `m`.

[Theorem.lean](Theorem.lean) also proves that every prime power `p^a`
with `a > 0` dividing the order of a class satisfies `p^a ≤ s`.
Mathlib's `lowerCentralSeries G (n - 1)` is the usual `γₙ(G)`.

## From a group ring relation to two substitutions

The [paper](../../../paper/Grp/bound/dimension_quotients_lcm.pdf) starts
with a witness for `x − 1 ∈ Iⁿ`. [FiniteReduction.lean](FiniteReduction.lean)
puts it in a finitely generated subgroup. [Presentation.lean](Presentation.lean)
lifts a Smith basis for the abelianization and adds the original generators
corrected by words in the lifts. These extra letters have abelian order one
and ensure surjectivity onto the subgroup.

For the resulting map `π : F → G`, take a commutator subgroup lift `w` of `x`.
[Relations.lean](Relations.lean) constructs families `U, V` with common
integer coefficients `zᵢ` and `π(Uᵢ) = π(Vᵢ)`. Their linear combinations
represent `w − 1` and `0` modulo `Iⁿ`, respectively. Keeping the coefficients
avoids repeating letters in equation (1).

## Why integrality through degree n − 2 suffices

Work in rational group rings modulo powers of the augmentation ideal.
[LogWord.lean](LogWord.lean) constructs the group-like series
`E = exp(m ∑ zᵢ log tᵢ)` on free generators `tᵢ`.
For a term of total degree at most `s`, list its logarithm degrees in
decreasing order. Then `i hᵢ ≤ h₁ + ⋯ + hᵢ ≤ s`, so each `i hᵢ` divides
`m`. Multiplying gives `k! ∏ hᵢ ∣ mᵏ`. [Lcm.lean](Lcm.lean) removes a
minimum recursively, leaving the order of noncommuting factors unchanged.

[Realization.lean](Realization.lean) finds a word `W` with `E − W ∈ Iᵈ`.
The full and linear substitutions agree on this error modulo `Iⁿ`.
[Evaluation.lean](Evaluation.lean) evaluates `E` at the full substitutions
as `wᵐ` and `1`, and at both linear substitutions as `1`.
Thus [LastLayer.lean](LastLayer.lean) obtains equation (8) in the form

    wᵐ W(U)⁻¹ W(V) − 1 = W(linear V) − W(linear U)   (mod Iⁿ).

Only the integral word occurs on the right. The left-hand group element
maps to `xᵐ` under `π`.

## One elimination argument for realization and descent

[Elimination.lean](Elimination.lean) removes a minimum-weight letter `a`,
replacing every other letter `b` by iterated brackets `ad(a)^i b`.
An integral left inverse reads off the new letters. Let `a` act as the
derivation sending `bᵢ` to `bᵢ₊₁` and `b` act by left multiplication by
`b₀`. Then `ad(a)^i b` acts by left multiplication by `bᵢ`.
[MagnusCoordinate.lean](MagnusCoordinate.lean) uses this inverse to
extract an integer coordinate from the truncated Magnus expansion.
The same induction serves twice.

* For realization, removing the coordinate of a group-like element
  preserves integrality and group-likeness. Reversing the steps gives `W`.
* For [descent](Descent.lean), coordinates below degree `d` vanish.
  In degree `d`, project to the letters whose abelian orders are divisible
  by `k`. Smith coordinates make the right-hand side of (8) divisible by
  `k` after this projection. Choose `k` to be the order of the selected
  bracket in `γ_d(G)/γ_(d+1)(G)`. This projection retains the bracket,
  so its coordinate is a multiple of its order. Order zero covers the
  infinite-order case and forces the coordinate to vanish.
