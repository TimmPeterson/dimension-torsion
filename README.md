# Dimension torsion

This project proves four results about integral dimension factors in Lean 4 with Mathlib.

1. For every prime `p`, some Lie ring has an element of order `p` in `D_(p+2)/γ_(p+2)`.
2. For every `n ≥ 1`, some Lie ring has an element of order `n` in some `D_m/γ_m`.
3. For every prime `p`, some group has an element of order `p` in `D_(p+2)/γ_(p+2)`.
4. For every group `G` and every `n ≥ 2`, the exponent of `D_n(G)/γ_n(G)` divides
   `lcm(1, …, n−2)`, with the empty lcm equal to `1`. See the [proof guide](DimTor/Grp/Bound/README.md)
   and the [paper](paper/Grp/bound/dimension_quotients_lcm.pdf).

All four are stated and proved in [DimTor/Theorems.lean](DimTor/Theorems.lean),
with checks allowing only `propext`, `Classical.choice`, and `Quot.sound`.

```text
DimTor/
  Theorems.lean          Main theorems and axiom checks
  Lie/Definitions.lean   Lie dimension subrings and factors
  Lie/pTor/              Prime-order theorem
  Lie/nTor/              Arbitrary finite-order theorem
  Grp/Definitions.lean   Group dimension subgroups and factors
  Grp/pTor/              Prime-order theorem
  Grp/Bound/             Exponent bound for all groups
paper/                  Source texts
scripts/                Verification tools
```

Run `lake build` to build the project and `lake env lean scripts/check_axioms.lean`
to audit all declarations.
