import DimTor.Grp.pTor.FreeGroupShear

/-! # The triangular group action for two marked inputs -/

namespace DimTor.Grp.pTor.TriangularAction

variable (X Y Z : Type*)

/-- The two copies of `Z` are the terminal and initial levels of a relation chain. -/
abbrev Letter := ((X ⊕ Y) ⊕ Z) ⊕ Z

variable {X Y Z}

def oldLetter (x : X) : Letter X Y Z := .inl (.inl (.inl x))
def markedLetter (y : Y) : Letter X Y Z := .inl (.inl (.inr y))
def terminalLetter (z : Z) : Letter X Y Z := .inl (.inr z)
def initialLetter (z : Z) : Letter X Y Z := .inr z

def oldMap : FreeGroup X →* FreeGroup (Letter X Y Z) := FreeGroup.map oldLetter

/-- Each stage fixes the generators occurring in its multiplying words. -/
def automorphism (w : Y → FreeGroup X) (r : Z → FreeGroup X) :
    MulAut (FreeGroup (Letter X Y Z)) :=
  FreeGroupShear.equiv (fun z : Z => (FreeGroup.of (.inr z) : FreeGroup ((X ⊕ Y) ⊕ Z))) *
    FreeGroupShear.extend (FreeGroupShear.equiv
      (fun z : Z => (FreeGroup.map Sum.inl (r z) : FreeGroup (X ⊕ Y)))) *
    FreeGroupShear.extend (FreeGroupShear.extend (FreeGroupShear.equiv w))

@[simp]
theorem automorphism_old (w : Y → FreeGroup X) (r : Z → FreeGroup X) (x : X) :
    automorphism w r (FreeGroup.of (oldLetter x)) = FreeGroup.of (oldLetter x) := by
  simp [automorphism, oldLetter]

theorem automorphism_oldMap (w : Y → FreeGroup X) (r : Z → FreeGroup X) (g : FreeGroup X) :
    automorphism w r (oldMap g) = oldMap g := by
  have h : (automorphism w r).toMonoidHom.comp oldMap = oldMap := by
    apply FreeGroup.ext_hom
    intro x
    simpa only [MonoidHom.comp_apply, oldMap, FreeGroup.map.of] using automorphism_old w r x
  exact DFunLike.congr_fun h g

@[simp]
theorem automorphism_marked (w : Y → FreeGroup X) (r : Z → FreeGroup X) (y : Y) :
    automorphism w r (FreeGroup.of (markedLetter y)) =
      FreeGroup.of (markedLetter y) * oldMap (w y) := by
  simp [automorphism, markedLetter]
  simp only [FreeGroup.map.comp]
  rfl

@[simp]
theorem automorphism_terminal (w : Y → FreeGroup X) (r : Z → FreeGroup X) (z : Z) :
    automorphism w r (FreeGroup.of (terminalLetter z)) =
      FreeGroup.of (terminalLetter z) * oldMap (r z) := by
  simp [automorphism, terminalLetter]
  simp only [FreeGroup.map.comp]
  rfl

@[simp]
theorem automorphism_initial (w : Y → FreeGroup X) (r : Z → FreeGroup X) (z : Z) :
    automorphism w r (FreeGroup.of (initialLetter z)) =
      FreeGroup.of (initialLetter z) * FreeGroup.of (terminalLetter z) := by
  simp [automorphism, initialLetter, terminalLetter]

end DimTor.Grp.pTor.TriangularAction
