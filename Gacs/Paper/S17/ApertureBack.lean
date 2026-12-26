module

public import Gacs.Paper.S17.AperturePair

/-! §17.2. Orient the actual paid links in either sweep. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r : Rims j.s} {n : ℕ}

/-- Left physical address for a rear link in either orientation. -/
def rearIndex {s : Level} (r : Rims s) (k n : ℕ) :=
  if r.rightward then r.behind k (n+1) else r.behind k n

/-- The inspected pair fits entirely inside the ordinary colony. -/
theorem rear_index (turn : k < r.length) (low : n < delta) :
    rearIndex r k n+1 < j.s.Q := by
  have old := r.enough turn (Nat.succ_le_of_lt low)
  have bound := r.enough turn low.le
  have large := r.staffed turn
  cases dir : r.rightward
  · simpa [rearIndex,Rims.behind,dir,Nat.add_assoc] using old
  have h := (large.1 dir).1
  simp [rearIndex,Rims.behind,dir] at bound ⊢
  omega

/-- Translate the physical left-right link into the directional
support requested by Watch-depth. -/
theorem heldPair.rear (turn : k < r.length) (low : n < delta)
    (pair : j.heldPair x t (rearIndex r k n)) :
    rearRow j.A x r k n t := by
  have large := r.staffed turn
  cases dir : r.rightward
  · simp only [rearIndex,rearRow,Rims.behind,dir,Bool.false_eq_true,ite_false,
      Bool.not_false] at pair ⊢
    rw [←Nat.add_assoc]
    refine ⟨pair.1,pair.2.1,forward_site _ _ _,?_⟩
    unfold Gap15.neighborsAt
    rw [forward_site]
    exact pair.2.2
  have side := (large.1 dir).1
  have h : r.addr k - n = r.addr k - (n+1) + 1 := by omega
  simp only [rearIndex,rearRow,Rims.behind,dir,ite_true,Bool.not_true] at pair ⊢
  rw [h]
  refine ⟨pair.2.1,pair.1,prior_site _ _ _,?_⟩
  unfold Gap15.neighborsAt
  rw [prior_site]
  exact Thirteen.swap _ _ _ pair.2.2

/-- The pair behind the last watched member also fits, unless that member is
the colony end. -/
theorem rear_index_far (turn : k < r.length)
    (inner : (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward)) :
    rearIndex r k delta+1 < j.s.Q := by
  obtain ⟨fits,deep⟩ := r.beyond turn inner
  have bound := r.enough turn (le_refl delta)
  cases dir : r.rightward
  · simpa [rearIndex,Rims.behind,dir,Nat.add_assoc] using fits
  have h := deep dir
  simp [rearIndex,Rims.behind,dir] at bound ⊢
  omega

/-- The directional row behind the last watched member. -/
theorem heldPair.rear_far (turn : k < r.length)
    (inner : (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward))
    (pair : j.heldPair x t (rearIndex r k delta)) :
    rearRow j.A x r k delta t := by
  obtain ⟨_,deep⟩ := r.beyond turn inner
  cases dir : r.rightward
  · simp only [rearIndex,rearRow,Rims.behind,dir,Bool.false_eq_true,ite_false,
      Bool.not_false] at pair ⊢
    rw [←Nat.add_assoc]
    refine ⟨pair.1,pair.2.1,forward_site _ _ _,?_⟩
    unfold Gap15.neighborsAt
    rw [forward_site]
    exact pair.2.2
  have side := deep dir
  have h : r.addr k - delta = r.addr k - (delta+1) + 1 := by omega
  simp only [rearIndex,rearRow,Rims.behind,dir,ite_true,Bool.not_true] at pair ⊢
  rw [h]
  refine ⟨pair.2.1,pair.1,prior_site _ _ _,?_⟩
  unfold Gap15.neighborsAt
  rw [prior_site]
  exact Thirteen.swap _ _ _ pair.2.2

/-- The part of the rear past the first donor lies entirely on
the already retained exterior, never on an uncertain old pitch. -/
theorem outside_rear (left : 2 ≤ r.L) (past : k ≤ n) :
    rearIndex r k n+1 < r.L ∨ r.R ≤ rearIndex r k n := by
  cases dir : r.rightward <;>
    simp only [rearIndex,Rims.behind,Rims.addr,dir,Bool.false_eq_true,ite_true,ite_false] <;> omega
end Stage

end
end Gacs.Paper.Frontier
