import DimTor.Lie.pTor.Theorem
import DimTor.Lie.nTor.Theorem
import DimTor.Grp.pTor.Theorem
import DimTor.Grp.Bound.Theorem

/-! # Dimension-torsion theorems

The axiom checks below reject any additional axiom, including `sorryAx`.
-/

namespace DimTor.Theorems

/-- Every prime occurs in the corresponding Lie dimension factor. -/
theorem lie_prime_torsion (p : ℕ) (hp : p.Prime) :
    ∃ (L : Type) (_ : LieRing L),
      ∃ z : Lie.dimensionFactor ℤ L (p + 2), addOrderOf z = p := by
  exact Lie.pTor.exists_prime_order_dimensionFactor p hp

/-- Every positive finite order occurs in some Lie dimension factor. -/
theorem lie_finite_order (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : LieRing L) (m : ℕ),
      ∃ z : Lie.dimensionFactor ℤ L m, addOrderOf z = n := by
  exact Lie.nTor.exists_order_dimensionFactor n hn

/-- Every prime occurs in the corresponding integral group dimension factor. -/
theorem group_prime_torsion (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G),
      ∃ z : Grp.dimensionFactor ℤ G (p + 2), orderOf z = p := by
  exact Grp.pTor.exists_prime_order_dimensionFactor p hp

/-- For every group, taking the lcm power sends `Dₙ(G)` into `γₙ(G)`. -/
theorem group_dimension_power {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n) {g : G}
    (hg : g ∈ Grp.dimensionSubgroup ℤ G n) :
    g ^ (Finset.Icc 1 (n - 2)).lcm id ∈ lowerCentralSeries G (n - 1) :=
  Grp.Bound.pow_mem_lowerCentralSeries hn hg

/-- The exponent of `Dₙ(G)/γₙ(G)` divides `lcm(1, …, n - 2)` for every group. -/
theorem group_exponent_bound (G : Type*) [Group G] (n : ℕ) (hn : 2 ≤ n) :
    Monoid.exponent (Grp.dimensionFactor ℤ G n) ∣ (Finset.Icc 1 (n - 2)).lcm id :=
  Grp.Bound.exponent_dvd G n hn

/-- info: 'DimTor.Theorems.lie_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lie_prime_torsion

/-- info: 'DimTor.Theorems.lie_finite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lie_finite_order

/-- info: 'DimTor.Theorems.group_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms group_prime_torsion

/-- info: 'DimTor.Theorems.group_dimension_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms group_dimension_power

/-- info: 'DimTor.Theorems.group_exponent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms group_exponent_bound

end DimTor.Theorems
