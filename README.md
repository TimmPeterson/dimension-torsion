# Dimension torsion

Lean 4 / Mathlib proofs of three results about integral dimension factors:

1. For every prime `p`, some Lie ring has an element of order `p` in `D_(p+2)/γ_(p+2)`.
2. For every `n ≥ 1`, some Lie ring has an element of order `n` in some `D_m/γ_m`.
3. For every prime `p`, some group has an element of order `p` in `D_(p+2)/γ_(p+2)`.

All three are stated and proved in [DimTor/Theorems.lean](DimTor/Theorems.lean),
with checks allowing only `propext`, `Classical.choice`, and `Quot.sound`.

```text
DimTor/
  Theorems.lean          Three main theorems and axiom checks
  Lie/Definitions.lean   Lie dimension subrings and factors
  Lie/pTor/              Prime-order theorem
  Lie/nTor/              Arbitrary finite-order theorem
  Grp/Definitions.lean   Group dimension subgroups and factors
  Grp/pTor/              Prime-order theorem
ref/                    Source texts
scripts/                Verification tools
```

Build: `lake build`. Full axiom audit: `lake env lean scripts/check_axioms.lean`.
