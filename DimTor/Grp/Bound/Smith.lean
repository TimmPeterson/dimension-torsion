import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Diagonal relations for a finite set of abelian generators

We include the zeros on the Smith diagonal. They account for the free
summands, and the same divisibility statements apply to them.
-/

namespace DimTor.Grp.Bound

noncomputable section

open Module

variable {X A : Type*} [Finite X] [AddCommGroup A]

/-- Diagonalize the kernel. A coordinate not hit by the Smith embedding has
order zero and every relation has zero in this coordinate. -/
theorem smith_coordinates (q : (X →₀ ℤ) →ₗ[ℤ] A) :
    ∃ (b : Basis X ℤ (X →₀ ℤ)) (c : X → ℕ),
      (∀ i, c i • q (b i) = 0) ∧
      (∀ v, q v = 0 → ∀ i, (c i : ℤ) ∣ b.repr v i) := by
  classical
  obtain ⟨n, S⟩ := (LinearMap.ker q).smithNormalForm Finsupp.basisSingleOne
  let c := Function.extend S.f (fun j => (S.a j).natAbs) (fun _ => 0)
  have he (j : Fin n) : c (S.f j) = (S.a j).natAbs :=
    S.f.injective.extend_apply _ _ _
  have hz (x : X) (hx : x ∉ Set.range S.f) : c x = 0 :=
    Function.extend_apply' _ _ _ hx
  refine ⟨S.bM, c, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range S.f
    · obtain ⟨j, rfl⟩ := hi
      have h := LinearMap.mem_ker.mp (S.bN j).property
      rw [S.snf, map_smul] at h
      rw [he, ← natCast_zsmul]
      obtain ⟨r, hr⟩ := (Int.dvd_natAbs.mpr (dvd_refl (S.a j)))
      rw [hr, mul_comm, mul_smul, h, smul_zero]
    · rw [hz i hi, zero_smul]
  · intro v hv i
    let m : LinearMap.ker q := ⟨v, hv⟩
    change (c i : ℤ) ∣ S.bM.repr m i
    by_cases hi : i ∈ Set.range S.f
    · obtain ⟨j, rfl⟩ := hi
      rw [he, Int.natAbs_dvd, S.repr_apply_embedding_eq_repr_smul, map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    · rw [S.repr_eq_zero_of_notMem_range m hi]
      exact dvd_zero _

/-- A linear expression in the retained basis vectors takes the kernel into
multiples of `k`. -/
theorem smith_multiple {M : Type*} [AddCommGroup M] (b : Basis X ℤ (X →₀ ℤ)) (c : X → ℕ)
    (k : ℕ) (f : (X →₀ ℤ) →ₗ[ℤ] M) (hf : ∀ i, ¬ k ∣ c i → f (b i) = 0)
    (v : X →₀ ℤ) (hv : ∀ i, (c i : ℤ) ∣ b.repr v i) : ∃ t, f v = k • t := by
  classical
  letI := Fintype.ofFinite X
  have he (i : X) : ∃ t, b.repr v i • f (b i) = k • t := by
    by_cases h : k ∣ c i
    · obtain ⟨r, hr⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h) (hv i)
      exact ⟨r • f (b i), by rw [hr, mul_smul, natCast_zsmul]⟩
    · exact ⟨0, by rw [hf i h, smul_zero, smul_zero]⟩
  choose t ht using he
  refine ⟨∑ i, t i, ?_⟩
  rw [← b.sum_repr v, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ht]

end

end DimTor.Grp.Bound
