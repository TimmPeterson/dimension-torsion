import DimTor.Grp.Bound.FiniteReduction
import DimTor.Grp.Bound.Presentation
import Mathlib.GroupTheory.Exponent

/-!
# The exponent of an integral group dimension factor

The least common multiple of the integers from 1 to `n - 2` annihilates
`Dₙ(G)/γₙ(G)` for every group and every `n ≥ 2`. The empty lcm is 1.
-/

namespace DimTor.Grp.Bound

/-- The power inclusion of the paper. Mathlib indexes the lower central
series starting at zero, so its term `n - 1` is `γₙ(G)`. -/
theorem pow_mem_lowerCentralSeries {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n) {g : G}
    (hg : g ∈ dimensionSubgroup ℤ G n) :
    g ^ bound (n - 2) ∈ lowerCentralSeries G (n - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 := ⟨n - 2, by omega⟩
  obtain ⟨H, X, _, π, hs, y, rfl, hy⟩ := finite_reduction hg
  obtain ⟨P⟩ := presentation_exists π hs
  exact lowerCentralSeries.map H.subtype (s + 1) (Subgroup.mem_map_of_mem H.subtype (P.power hy))

/-- The exponent divides the stated lcm, even for infinitely generated groups. -/
theorem exponent_dvd (G : Type*) [Group G] (n : ℕ) (hn : 2 ≤ n) :
    Monoid.exponent (dimensionFactor ℤ G n) ∣ bound (n - 2) := by
  apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
  let N := (lowerCentralSeries G (n - 1)).comap (dimensionSubgroup ℤ G n).subtype
  intro z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N z
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact pow_mem_lowerCentralSeries hn a.property

/-- The numerical upper bound on the exponent. -/
theorem exponent_le (G : Type*) [Group G] (n : ℕ) (hn : 2 ≤ n) :
    Monoid.exponent (dimensionFactor ℤ G n) ≤ bound (n - 2) :=
  Nat.le_of_dvd (bound_pos _) (exponent_dvd G n hn)

/-- Every nontrivial prime power dividing the order of a class is at most `n - 2`. -/
theorem prime_pow_le_of_dvd_order {G : Type*} [Group G] {n p a : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (ha : 0 < a) {z : dimensionFactor ℤ G n} (hz : p ^ a ∣ orderOf z) :
    p ^ a ≤ n - 2 :=
  prime_pow_le_of_dvd_bound hp ha (hz.trans (Monoid.exponent_dvd.mp (exponent_dvd G n hn) z))

end DimTor.Grp.Bound
