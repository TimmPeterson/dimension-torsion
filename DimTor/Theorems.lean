import DimTor.Lie.pTor.Theorem
import DimTor.Lie.nTor.Theorem
import DimTor.Grp.pTor.Theorem

/-! # The three dimension-torsion theorems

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

/-- info: 'DimTor.Theorems.lie_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lie_prime_torsion

/-- info: 'DimTor.Theorems.lie_finite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lie_finite_order

/-- info: 'DimTor.Theorems.group_prime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms group_prime_torsion

end DimTor.Theorems
