import DimTor.Grp.pTor.Presentation
import DimTor.Grp.pTor.WeightedWords

/-! # Lower-central bounds for the triangular presentation -/

namespace DimTor.Grp.pTor.Presentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TriangularAction
open scoped commutatorElement

variable {X Y Z : Type*} (c : ℕ) (w : Y → FreeGroup X) (r : Z → FreeGroup X)

def generators : Set (Group c w r) := Set.range (generator c w r) ∪ {q c w r}

theorem generators_closure : Subgroup.closure (generators c w r) = ⊤ := by
  let K := Subgroup.closure (generators c w r)
  have hbase (g : FreeGroup (Letter X Y Z)) : baseMap c w r g ∈ K := by
    induction g using FreeGroup.induction_on with
    | C1 => simpa only [map_one] using K.one_mem
    | of i => exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
    | inv_of i hi => simpa only [map_inv] using K.inv_mem hi
    | mul g h hg hh => simpa only [map_mul] using K.mul_mem hg hh
  have hq : q c w r ∈ K := Subgroup.subset_closure (Or.inr rfl)
  apply top_unique
  intro a _
  change a ∈ K
  rw [← SemidirectProduct.inl_left_mul_inr_right a]
  apply K.mul_mem
  · obtain ⟨g, hg⟩ := MagnusModel.quotientMap_surjective ℤ (Letter X Y Z) c a.left
    simpa only [baseMap, MonoidHom.comp_apply, hg] using hbase g
  · have he : q c w r ^ (-a.right.toAdd) = SemidirectProduct.inr a.right := by
      rw [q, ← map_zpow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
    rw [← he]
    exact K.zpow_mem hq _

abbrev WeightedLetter (X Y Z : Type*) := Letter X Y Z ⊕ (Y ⊕ Z)

def weightedInput : WeightedLetter X Y Z → Group c w r
  | .inl i => generator c w r i
  | .inr (.inl y) => oldWord c w r (w y)
  | .inr (.inr z) => oldWord c w r (r z)

def inputWeight : WeightedLetter X Y Z → ℕ
  | .inl (.inl (.inr _)) => 2
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

theorem inputWeight_pos (i : WeightedLetter X Y Z) : 0 < inputWeight i := by
  rcases i with (((x | y) | z) | z) | (y | z) <;> simp only [inputWeight] <;> omega

def weightedFiltration (m : ℕ) : Subgroup (Group c w r) :=
  WeightedWords.filtration (weightedInput c w r) inputWeight m

theorem weightedInput_mem (i : WeightedLetter X Y Z) :
    weightedInput c w r i ∈ weightedFiltration c w r (inputWeight i) :=
  WeightedWords.letter_mem _ _ i

private theorem commutator_mem_of_inv_inv_mem {G : Type*} [_root_.Group G]
    (N : Subgroup G) [N.Normal] {x y : G} (h : ⁅x⁻¹, y⁻¹⁆ ∈ N) : ⁅x, y⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have hh : Commute (q x⁻¹) (q y⁻¹) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr h
  have hh' : Commute (q x) (q y) := by
    simpa only [map_inv, inv_inv] using hh.inv_left.inv_right
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  exact hh'.commutator_eq

instance weightedFiltration_normal (m : ℕ) : (weightedFiltration c w r m).Normal :=
  WeightedWords.normal _ _ _

theorem commutator_weightedInput_q (i : WeightedLetter X Y Z) :
    ⁅weightedInput c w r i, q c w r⁆ ∈ weightedFiltration c w r (inputWeight i + 1) := by
  apply commutator_mem_of_inv_inv_mem
  rcases i with (((x | y) | z) | z) | (y | z)
  · change ⁅(generator c w r (oldLetter x))⁻¹, (q c w r)⁻¹⁆ ∈ weightedFiltration c w r 2
    rw [commutator_old]
    exact Subgroup.one_mem _
  · change ⁅(generator c w r (markedLetter y))⁻¹, (q c w r)⁻¹⁆ ∈ weightedFiltration c w r 2
    rw [commutator_marked]
    exact weightedInput_mem c w r (.inr (.inl y))
  · change ⁅(generator c w r (terminalLetter z))⁻¹, (q c w r)⁻¹⁆ ∈ weightedFiltration c w r 3
    rw [commutator_terminal]
    exact weightedInput_mem c w r (.inr (.inr z))
  · change ⁅(generator c w r (initialLetter z))⁻¹, (q c w r)⁻¹⁆ ∈ weightedFiltration c w r 2
    rw [commutator_initial]
    exact weightedInput_mem c w r (.inl (terminalLetter z))
  · change ⁅(baseMap c w r (oldMap (w y)))⁻¹, (q c w r)⁻¹⁆ ∈ _
    rw [commutator_baseMap, automorphism_oldMap, inv_mul_cancel, map_one]
    exact Subgroup.one_mem _
  · change ⁅(baseMap c w r (oldMap (r z)))⁻¹, (q c w r)⁻¹⁆ ∈ _
    rw [commutator_baseMap, automorphism_oldMap, inv_mul_cancel, map_one]
    exact Subgroup.one_mem _

theorem commutator_weightedInput_generator (i : WeightedLetter X Y Z) (j : Letter X Y Z) :
    ⁅weightedInput c w r i, generator c w r j⁆ ∈ weightedFiltration c w r (inputWeight i + 1) := by
  apply WeightedWords.antitone _ _ (Nat.add_le_add_left (inputWeight_pos (.inl j)) (inputWeight i))
  exact WeightedWords.commutator_le _ _ _ _
    (Subgroup.commutator_mem_commutator (weightedInput_mem c w r i) (weightedInput_mem c w r (.inl j)))

theorem weightedInput_commutator_top (i : WeightedLetter X Y Z) :
    ⁅Subgroup.normalClosure {weightedInput c w r i}, ⊤⁆ ≤
      weightedFiltration c w r (inputWeight i + 1) := by
  apply commutator_normalClosure_top_le _ (generators c w r) _ (generators_closure c w r)
  rintro _ rfl _ (⟨j, rfl⟩ | rfl)
  · exact commutator_weightedInput_generator c w r i j
  · exact commutator_weightedInput_q c w r i

theorem lowerCentralSeries_one_le_weighted :
    lowerCentralSeries (Group c w r) 1 ≤ weightedFiltration c w r 2 := by
  have h := commutator_closure_le (generators c w r) (generators c w r)
    (weightedFiltration c w r 2) (by
      rintro _ (⟨i, rfl⟩ | rfl) _ (⟨j, rfl⟩ | rfl)
      · exact WeightedWords.antitone _ _ (Nat.add_le_add_right (inputWeight_pos (.inl i)) 1)
          (commutator_weightedInput_generator c w r (.inl i) j)
      · exact WeightedWords.antitone _ _ (Nat.add_le_add_right (inputWeight_pos (.inl i)) 1)
          (commutator_weightedInput_q c w r (.inl i))
      · rw [← commutatorElement_inv]
        apply Subgroup.inv_mem
        exact WeightedWords.antitone _ _ (Nat.add_le_add_right (inputWeight_pos (.inl j)) 1)
          (commutator_weightedInput_q c w r (.inl j))
      · simp)
  simpa only [generators_closure] using h

theorem lowerCentralSeries_le_weighted (m : ℕ) :
    lowerCentralSeries (Group c w r) (m + 1) ≤ weightedFiltration c w r (m + 2) :=
  WeightedWords.lowerCentralSeries_le _ _ (weightedInput_commutator_top c w r)
    (lowerCentralSeries_one_le_weighted c w r) m

end

end DimTor.Grp.pTor.Presentation
