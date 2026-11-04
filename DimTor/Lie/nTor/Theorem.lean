import DimTor.Lie.nTor.Realization

/-! # Every positive finite order occurs in a Lie dimension factor -/

namespace DimTor.Lie.nTor

/-- For every positive integer `n`, some Lie dimension factor contains an
element of additive order exactly `n`. -/
theorem exists_order_dimensionFactor (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : LieRing L) (m : ℕ),
      ∃ z : dimensionFactor ℤ L m, addOrderOf z = n := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨c, M, _, hc, hsum, hsep⟩ :=
    exists_finite_tuple_costs (TupleRelation.Index k) (Fin (k + 1))
  refine ⟨IntegralModel.Ring (fun a => c a.1 a.2) M, inferInstance, k + 1 + M, ?_⟩
  exact IntegralModel.realize c M hc hsum (by simpa only [Fintype.card_fin] using hsep)

end DimTor.Lie.nTor
