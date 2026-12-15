import DimTor.Grp.Bound.Collection
import Mathlib.GroupTheory.OrderOfElement

/-!
# Orders of commutators and projections of alphabets

For each modulus `k` retain the letters whose abelian orders are multiples of
`k`. A bracket word is either retained in full or becomes the identity. Its
own order in the corresponding lower central factor is one modulus for
which it is retained, including order zero in the infinite-order case.
-/

namespace DimTor.Grp.Bound

noncomputable section

open scoped commutatorElement
open pTor

variable {G X : Type*} [Group G]

private theorem comm_pow {x y : G} (hc : Commute x ⁅x, y⁆) (k : ℕ) :
    ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ]
    calc
      _ = (x * ⁅x ^ k, y⁆ * x⁻¹) * ⁅x, y⁆ := by simp only [commutatorElement_def]; group
      _ = _ := by rw [ih, (hc.pow_right k).eq, mul_inv_cancel_right]

/-- Taking a power in one input of a commutator is linear in the leading layer. -/
theorem comm_pow_deeper {x y : G} {m n k : ℕ}
    (hx : x ∈ lowerCentralSeries G m) (hy : y ∈ lowerCentralSeries G n)
    (hp : x ^ k ∈ lowerCentralSeries G (m + 1)) :
    ⁅x, y⁆ ^ k ∈ lowerCentralSeries G (m + n + 2) := by
  let q := QuotientGroup.mk' (lowerCentralSeries G (m + n + 2))
  have hc : Commute (q x) ⁅q x, q y⁆ := by
    rw [← map_commutatorElement, ← commutatorElement_eq_one_iff_commute,
      ← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact lowerCentralSeries_antitone (by omega : m + n + 2 ≤ m + (m + n + 1) + 1)
      (commutator_mem_lowerCentralSeries hx (commutator_mem_lowerCentralSeries hx hy))
  apply (QuotientGroup.eq_one_iff _).mp
  change q (⁅x, y⁆ ^ k) = 1
  rw [map_pow, map_commutatorElement, ← comm_pow hc, ← map_pow, ← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact lowerCentralSeries_antitone (by omega : m + n + 2 ≤ m + 1 + n + 1)
    (commutator_mem_lowerCentralSeries hp hy)

def period (d : ℕ) (g : G) : ℕ := orderOf (QuotientGroup.mk' (lowerCentralSeries G d) g)

theorem period_dvd {g : G} {d k : ℕ} : period d g ∣ k ↔ g ^ k ∈ lowerCentralSeries G d := by
  rw [period, orderOf_dvd_iff_pow_eq_one, ← map_pow]
  exact QuotientGroup.eq_one_iff _

theorem period_dvd_int {g : G} {d : ℕ} {k : ℤ} :
    (period d g : ℤ) ∣ k ↔ g ^ k ∈ lowerCentralSeries G d := by
  rw [period, orderOf_dvd_iff_zpow_eq_one, ← map_zpow]
  exact QuotientGroup.eq_one_iff _

private theorem period_left {x y : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx : x ∈ lowerCentralSeries G (m - 1)) (hy : y ∈ lowerCentralSeries G (n - 1)) :
    period (m + n) ⁅x, y⁆ ∣ period m x := by
  apply period_dvd.mpr
  rw [show m + n = m - 1 + (n - 1) + 2 by omega]
  apply comm_pow_deeper hx hy
  rw [Nat.sub_add_cancel hm]
  exact period_dvd.mp dvd_rfl

private theorem period_right {x y : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx : x ∈ lowerCentralSeries G (m - 1)) (hy : y ∈ lowerCentralSeries G (n - 1)) :
    period (m + n) ⁅x, y⁆ ∣ period n y := by
  rw [Nat.add_comm, ← commutatorElement_inv y x, period, map_inv, orderOf_inv]
  exact period_left hn hm hy hx

/-- Erase all letters whose prescribed abelian orders are not divisible by `k`. -/
def retain (c : X → ℕ) (k : ℕ) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift fun x => if k ∣ c x then FreeGroup.of x else 1

@[simp]
theorem retain_of (c : X → ℕ) (k : ℕ) (x : X) :
    retain c k (FreeGroup.of x) = if k ∣ c x then FreeGroup.of x else 1 := by
  simp [retain]

theorem retain_word (c : X → ℕ) (k : ℕ) (t : FreeMagma X) :
    retain c k (Words.eval FreeGroup.of t) = 1 ∨
      retain c k (Words.eval FreeGroup.of t) = Words.eval FreeGroup.of t := by
  induction t using FreeMagma.rec with
  | of x =>
    rw [Words.eval, retain_of]
    split <;> simp
  | mul s t hs ht =>
    rw [Words.eval, map_commutatorElement]
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp [hs, ht]

theorem retain_of_dvd_period (π : FreeGroup X →* G) (c : X → ℕ)
    (hc : ∀ i, π (FreeGroup.of i) ^ c i ∈ lowerCentralSeries G 1)
    (k : ℕ) (t : FreeMagma X)
    (h : k ∣ period t.length (π (Words.eval FreeGroup.of t))) :
    retain c k (Words.eval FreeGroup.of t) = Words.eval FreeGroup.of t := by
  induction t using FreeMagma.rec with
  | of x =>
    rw [Words.eval, retain_of, if_pos (dvd_trans h (period_dvd.mpr (hc x)))]
  | mul s t hs ht =>
    have hword (u : FreeMagma X) :
        π (Words.eval FreeGroup.of u) ∈ lowerCentralSeries G (u.length - 1) := by
      rw [Words.map_eval]
      exact Words.eval_mem_lowerCentralSeries_length _ _
    rw [FreeMagma.length, Words.eval, map_commutatorElement] at h
    rw [Words.eval, map_commutatorElement,
      hs (h.trans (period_left s.length_pos t.length_pos (hword s) (hword t))),
      ht (h.trans (period_right s.length_pos t.length_pos (hword s) (hword t)))]

end

end DimTor.Grp.Bound
