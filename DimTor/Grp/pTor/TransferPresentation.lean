import DimTor.Grp.pTor.Presentation
import DimTor.Grp.pTor.PalindromicWords

/-! # A group presentation for an additive group with marked elements

Marked squares, auxiliary cubes, and palindromic fourth-power relations use
the same even scale. The auxiliary letters are included at every prime.
-/

namespace DimTor.Grp.pTor.TransferPresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [AddCommGroup A] (B : Set A) (c s : ℕ)

def markedWord : B ⊕ A → FreeGroup A
  | .inl b => FreeGroup.of b.val ^ (2 * s) ^ 2
  | .inr a => FreeGroup.of a ^ (2 * s) ^ 3

def relationWord (ab : A × A) : FreeGroup A :=
  PalindromicWords.word [FreeGroup.of (ab.1 + ab.2), (FreeGroup.of ab.1)⁻¹,
    (FreeGroup.of ab.2)⁻¹] ^ (8 * s ^ 4)

abbrev Group := Presentation.Group c (markedWord B s) (relationWord (A := A) s)

def old (a : A) : Group B c s :=
  Presentation.oldWord c (markedWord B s) (relationWord s) (FreeGroup.of a)

theorem marked_power_mem (b : B) :
    old B c s b.val ^ (2 * s) ^ 2 ∈ lowerCentralSeries (Group B c s) 1 := by
  simpa only [markedWord, map_pow, old] using
    Presentation.marked_mem_lowerCentralSeries c (markedWord B s) (relationWord s) (.inl b)

theorem auxiliary_power_mem (a : A) :
    old B c s a ^ (2 * s) ^ 3 ∈ lowerCentralSeries (Group B c s) 1 := by
  simpa only [markedWord, map_pow, old] using
    Presentation.marked_mem_lowerCentralSeries c (markedWord B s) (relationWord s) (.inr a)

theorem relation_power_mem (a b : A) :
    PalindromicWords.word [old B c s (a + b), (old B c s a)⁻¹, (old B c s b)⁻¹] ^ (8 * s ^ 4) ∈
      lowerCentralSeries (Group B c s) 2 := by
  simpa only [relationWord, map_pow, PalindromicWords.map_word, List.map_cons, List.map_nil,
    map_inv, old] using
      Presentation.relation_mem_lowerCentralSeries c (markedWord B s) (relationWord s) (a, b)

abbrev Algebra := MonoidAlgebra ℤ (Group B c s)

def difference (a : A) : Algebra B c s := MonoidAlgebra.of ℤ _ (old B c s a) - 1

theorem difference_mem (a : A) : difference B c s a ∈ augmentationIdeal ℤ (Group B c s) :=
  of_sub_one_mem_augmentationIdeal ℤ _ _

private theorem power_linear_mem {G : Type*} [_root_.Group G] (g : G) (m : ℕ)
    (hm : g ^ m ∈ lowerCentralSeries G 1) :
    m • (MonoidAlgebra.of ℤ G g - 1) ∈ augmentationIdeal ℤ G ^ 2 := by
  have hpow := (mem_dimensionSubgroup ℤ G).mp (lowerCentralSeries_le_dimensionSubgroup 1 hm)
  rw [map_pow] at hpow
  have hsq : (MonoidAlgebra.of ℤ G g - 1) * (MonoidAlgebra.of ℤ G g - 1) ∈
      augmentationIdeal ℤ G ^ 2 := by
    simpa only [← pow_two] using
      (augmentationIdeal ℤ G).pow_mem_pow (of_sub_one_mem_augmentationIdeal ℤ G g) 2
  have h := (augmentationIdeal ℤ G ^ 2).sub_mem hpow
    (pow_sub_one_sub_nsmul_mem (augmentationIdeal ℤ G ^ 2) _ hsq m)
  simpa only [sub_sub_cancel] using h

theorem marked_linear_mem (b : B) :
    (2 * s) ^ 2 • difference B c s b.val ∈ augmentationIdeal ℤ (Group B c s) ^ 2 :=
  power_linear_mem _ _ (marked_power_mem B c s b)

theorem auxiliary_linear_mem (a : A) :
    (2 * s) ^ 3 • difference B c s a ∈ augmentationIdeal ℤ (Group B c s) ^ 2 :=
  power_linear_mem _ _ (auxiliary_power_mem B c s a)

theorem relation_log_mem (a b : A) :
    (8 * s ^ 4) • (logTwice (MonoidAlgebra.of ℤ _ (old B c s (a + b))) -
      logTwice (MonoidAlgebra.of ℤ _ (old B c s a)) -
        logTwice (MonoidAlgebra.of ℤ _ (old B c s b))) ∈
          augmentationIdeal ℤ (Group B c s) ^ 3 := by
  let f := MonoidAlgebra.of ℤ (Group B c s)
  let I := augmentationIdeal ℤ (Group B c s)
  have hf : ∀ g, f g - 1 ∈ I := of_sub_one_mem_augmentationIdeal ℤ _
  have hpow : f (PalindromicWords.word
      [old B c s (a + b), (old B c s a)⁻¹, (old B c s b)⁻¹]) ^ (2 * (4 * s ^ 4)) - 1 ∈ I ^ 3 := by
    rw [show 2 * (4 * s ^ 4) = 8 * s ^ 4 by ring, ← map_pow]
    exact (mem_dimensionSubgroup ℤ _).mp
      (lowerCentralSeries_le_dimensionSubgroup 2 (relation_power_mem B c s a b))
  have h := PalindromicWords.power_logTwice_sum_mem f I hf
    [old B c s (a + b), (old B c s a)⁻¹, (old B c s b)⁻¹] (4 * s ^ 4) hpow
  rw [show 2 * (4 * s ^ 4) = 8 * s ^ 4 by ring] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have h' := (I ^ 3).sub_mem h ((I ^ 3).toAddSubgroup.nsmul_mem
    ((I ^ 3).add_mem (logTwice_inv_add_mem f I hf (old B c s a))
      (logTwice_inv_add_mem f I hf (old B c s b))) (8 * s ^ 4))
  convert h' using 1
  simp only [smul_add, smul_sub]
  abel

theorem square_linear_mem (a : A) :
    (8 * s ^ 4) • difference B c s a ^ 2 ∈ augmentationIdeal ℤ (Group B c s) ^ 3 := by
  let I := augmentationIdeal ℤ (Group B c s)
  have hd : difference B c s a ∈ I ^ 1 := by
    simpa only [Submodule.pow_one] using difference_mem B c s a
  have h := mul_mem_ideal_pow I (auxiliary_linear_mem B c s a) hd
  have h' := (I ^ 3).toAddSubgroup.nsmul_mem h s
  simpa only [smul_mul_assoc, ← pow_two, smul_smul,
    show s * (2 * s) ^ 3 = 8 * s ^ 4 by ring] using h'

/-- The fourth-power scale makes the old letters additive through degree two. -/
theorem additive_relation_mem (a b : A) :
    (2 * s) ^ 4 • (difference B c s (a + b) - difference B c s a - difference B c s b) ∈
      augmentationIdeal ℤ (Group B c s) ^ 3 := by
  let I := augmentationIdeal ℤ (Group B c s)
  have hsq := (I ^ 3).sub_mem ((I ^ 3).sub_mem (square_linear_mem B c s (a + b))
    (square_linear_mem B c s a)) (square_linear_mem B c s b)
  have h := (I ^ 3).add_mem (relation_log_mem B c s a b) hsq
  change (2 * s) ^ 4 • _ ∈ I ^ 3
  convert h using 1
  simp only [logTwice, difference, smul_sub, smul_smul,
    show 8 * s ^ 4 * 2 = (2 * s) ^ 4 by ring]
  abel

end

end DimTor.Grp.pTor.TransferPresentation
