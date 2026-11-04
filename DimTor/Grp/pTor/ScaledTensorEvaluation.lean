import DimTor.Lie.pTor.FilteredWords
import DimTor.Lie.pTor.MultilinearEvaluation
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

/-! # A tensor evaluation with a single overall scalar

Additivity modulo the third ideal power makes a scaled product of `n` input
differences multilinear modulo the `(n+2)`nd power. Projection to a tensor
power then gives a linear map on the additive tensor algebra.
-/

namespace DimTor.Grp.pTor.ScaledTensorEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DimTor.Lie.pTor
open scoped TensorProduct BigOperators

variable {A S : Type*} [AddCommGroup A] [Ring S]
variable (I : Ideal S) [I.IsTwoSided] (n : ℕ) (e : ℤ) (d : A → S)

def raw (x : Fin n → A) : S ⧸ I ^ (n + 2) :=
  Ideal.Quotient.mk _ (e • MultilinearMap.mkPiAlgebraFin ℤ n S (d ∘ x))

private theorem product_update_mem (v : Fin n → S) (hv : ∀ i, v i ∈ I)
    (i : Fin n) {z : S} (hz : z ∈ I ^ 3) :
    MultilinearMap.mkPiAlgebraFin ℤ n S (Function.update v i z) ∈ I ^ (n + 2) := by
  let w : Fin n → ℕ := fun j => if j = i then 3 else 1
  have hval (j : Fin n) : Function.update v i z j ∈ I ^ w j := by
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self, w, if_pos rfl] using hz
    · simpa only [Function.update_of_ne h, w, if_neg h, Submodule.pow_one] using hv j
  have hw : (List.ofFn w).sum = n + 2 := by
    have he : w = fun j => 1 + if j = i then 2 else 0 := by
      funext j
      dsimp only [w]
      split_ifs <;> rfl
    rw [he, List.sum_ofFn, Finset.sum_add_distrib]
    simp
  have h := product_mem_ideal_pow I (Function.update v i z) w hval (List.ofFn id)
  simpa only [List.map_ofFn, Function.comp_def, id_eq, hw] using h

theorem raw_update_add (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3)
    (x : Fin n → A) (i : Fin n) (a b : A) :
    raw I n e d (Function.update x i (a + b)) =
      raw I n e d (Function.update x i a) + raw I n e d (Function.update x i b) := by
  apply sub_eq_zero.mp
  rw [sub_add_eq_sub_sub]
  simp only [raw, ← map_sub, ← smul_sub, Function.comp_update]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← MultilinearMap.map_update_sub, ← MultilinearMap.map_update_sub,
    ← MultilinearMap.map_update_smul]
  exact product_update_mem I n (d ∘ x) (fun j => hd (x j)) i (hadd a b)

def multilinear (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3) :
    MultilinearMap ℤ (fun _ : Fin n => A) (S ⧸ I ^ (n + 2)) :=
  MultilinearMap.mk' (raw I n e d) (raw_update_add I n e d hd hadd) (by
    intro x i r a
    let h : A →+ S ⧸ I ^ (n + 2) :=
      AddMonoidHom.mk' (fun b => raw I n e d (Function.update x i b))
        (raw_update_add I n e d hd hadd x i)
    exact h.map_zsmul a r)

def tensorMap (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3) :
    TensorAlgebra ℤ A →ₗ[ℤ] S ⧸ I ^ (n + 2) :=
  (PiTensorProduct.lift (multilinear I n e d hd hadd)).comp
    ((DirectSum.component ℤ ℕ (fun k => ⨂[ℤ]^k A) n).comp TensorAlgebra.toDirectSum.toLinearMap)

theorem tensorMap_tprod (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3) (x : Fin n → A) :
    tensorMap I n e d hd hadd (TensorAlgebra.tprod ℤ A n x) = raw I n e d x := by
  simp only [tensorMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TensorAlgebra.toDirectSum_tensorPower_tprod]
  have hc : (DirectSum.component ℤ ℕ (fun k => ⨂[ℤ]^k A) n)
      (DirectSum.of _ n (PiTensorProduct.tprod ℤ x)) = PiTensorProduct.tprod ℤ x :=
    DirectSum.component.lof_self ℤ n _
  rw [hc, PiTensorProduct.lift.tprod]
  rfl

theorem tensorMap_word (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3)
    (xs : List A) (hxs : xs.length = n) :
    tensorMap I n e d hd hadd ((xs.map (TensorAlgebra.ι ℤ)).prod) =
      Ideal.Quotient.mk _ (e • (xs.map d).prod) := by
  subst n
  have h := tensorMap_tprod I xs.length e d hd hadd xs.get
  have hι : (List.ofFn fun i => TensorAlgebra.ι ℤ (xs.get i)) = xs.map (TensorAlgebra.ι ℤ) := by
    change List.ofFn ((TensorAlgebra.ι ℤ) ∘ xs.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  simpa only [TensorAlgebra.tprod_apply, raw, MultilinearMap.mkPiAlgebraFin_apply,
    hι, ← List.map_ofFn, List.ofFn_get] using h

theorem tensorMap_associativeEval {X : Type*} (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3) (f : X → A)
    (P : MonoidAlgebra ℤ (FreeMonoid X))
    (hP : ∀ xs ∈ P.support, xs.toList.length = n) :
    tensorMap I n e d hd hadd (associativeEval (fun i => TensorAlgebra.ι ℤ (f i)) P) =
      Ideal.Quotient.mk _ (e • associativeEval (d ∘ f) P) := by
  classical
  simp only [associativeEval_eq_sum, map_sum, map_smul, Finset.smul_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro xs hxs
  have hw := tensorMap_word I n e d hd hadd (xs.toList.map f)
    (by simpa only [List.length_map] using hP xs hxs)
  simp only [List.map_map, Function.comp_def] at hw
  rw [hw, map_zsmul, smul_comm]
  rfl

theorem tensorMap_lift {X : Type*} (hd : ∀ a, d a ∈ I)
    (hadd : ∀ a b, e • (d (a + b) - d a - d b) ∈ I ^ 3) (f : X → A)
    {z : FreeLieAlgebra ℤ X}
    (hz : z ∈ Submodule.span ℤ (Dynkin.eval (FreeLieAlgebra.of ℤ) ''
      {t : FreeMagma X | t.length = n})) :
    tensorMap I n e d hd hadd (FreeLieAlgebra.lift ℤ (fun i => TensorAlgebra.ι ℤ (f i)) z) =
      Ideal.Quotient.mk _ (e • FreeLieAlgebra.lift ℤ (d ∘ f) z) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    change t.length = n at ht
    have hP (xs : FreeMonoid X) (hxs : xs ∈ (Dynkin.expand (R := ℤ) t).support) :
        xs.toList.length = n := by
      have h := congrArg Multiset.card (Dynkin.multiset_of_mem_expand_support t xs hxs)
      simpa only [Multiset.coe_card, Dynkin.card_weight_singleton, ht] using h
    have he (v : X → S) : associativeEval v (Dynkin.expand (R := ℤ) t) = Dynkin.eval v t := by
      have hh := Dynkin.lift_eval (R := ℤ) (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) t
      change FreeLieAlgebra.lift ℤ _ (Dynkin.eval (FreeLieAlgebra.of ℤ) t) = Dynkin.expand t at hh
      rw [← hh]
      rw [associativeEval_lift, Dynkin.lift_eval]
    have h := tensorMap_associativeEval I n e d hd hadd f (Dynkin.expand t) hP
    have he' : associativeEval (fun i => TensorAlgebra.ι ℤ (f i)) (Dynkin.expand (R := ℤ) t) =
        Dynkin.eval (fun i => TensorAlgebra.ι ℤ (f i)) t := by
      have hh := Dynkin.lift_eval (R := ℤ) (fun i : X => MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)) t
      change FreeLieAlgebra.lift ℤ _ (Dynkin.eval (FreeLieAlgebra.of ℤ) t) = Dynkin.expand t at hh
      rw [← hh]
      rw [associativeEval_lift, Dynkin.lift_eval]
    simpa only [Dynkin.lift_eval, he, he'] using h
  | zero => simp
  | add z z' _ _ hz hz' => simp only [map_add, smul_add, hz, hz']
  | smul r z _ hz => simp only [map_smul, map_zsmul, smul_comm e r, hz]

end

end DimTor.Grp.pTor.ScaledTensorEvaluation
