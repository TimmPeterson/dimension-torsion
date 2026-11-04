import DimTor.Grp.pTor.SeedNonvanishing

/-! # Prime torsion in group dimension factors -/

namespace DimTor.Grp.pTor

/-- Every prime occurs as the order of an element in the `(p + 2)`-nd
integral dimension factor of a group. -/
theorem exists_prime_order_dimensionFactor (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G), ∃ z : dimensionFactor ℤ G (p + 2), orderOf z = p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.two_le).symm⟩
  exact SeedPolynomial.exists_prime_order_group n hp

end DimTor.Grp.pTor
