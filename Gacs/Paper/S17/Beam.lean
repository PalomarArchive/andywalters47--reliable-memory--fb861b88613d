module

public import Gacs.Paper.S17.Local

/-! Lemma 17.2(4). Nearest-neighbour triple at each member of a
frozen shoulder, pointing to the other beam at index zero. No
caller may supply an independent input to a cell instead of those
three actual records. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (v w : Beam s)

def facing (t i : ℕ) := if i = 0 then w.cell t 0 else v.cell t (i-1)

def triple (t i : ℕ) : Input (Marked s) :=
  ⟨v.cell t i,fun r => if r = v.toward then facing v w t i else v.cell t (i+1),fun _ => true⟩

/-- The two directed reads recover precisely the incoming and rear
letters. The near endpoint listens to the other shoulder. -/
theorem reads (t i : ℕ) :
    (triple v w t i).side v.toward = facing v w t i ∧
    (triple v w t i).side (!v.toward) = v.cell t (i+1) := by
  simp [triple]

/-- Physical alignment of member neighbours works in reverse too. -/
theorem reversed {x y : Cell s} {j : Bool} (h : Matched x y j) : Matched y x (!j) :=
  ⟨h.that,h.this,by rw [h.next,reverse_sign]; omega,h.fit.symm⟩

variable {v w} {t i : ℕ}

def contact (v w : Beam s) (t : ℕ) :=
  Matched (v.cell t 0).toCell (w.cell t 0).toCell v.toward

/-- Both neighbours in a local correction at or behind contact pass
the true member, address and colour tests. -/
theorem alignment (q : contact v w t) (p : i < v.d) (j : Bool) :
    (triple v w t i).adjacent j ∧ Matched (v.cell t i).toCell
      ((triple v w t i).side j).toCell j := by
  refine ⟨rfl,?_⟩
  rcases show j = v.toward ∨ j = !v.toward by cases j <;> cases v.toward <;> decide with rfl|rfl
  · rw [(reads v w t i).1]
    cases i with
    | zero => exact q
    | succ i =>
      simp only [facing,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      simpa using reversed (v.members t i (by omega))
  rw [(reads v w t i).2]
  exact v.members t i p

def marked (v : Beam s) (t : ℕ) :=
  ∀ i, i ≤ v.d → points (v.cell t i).frozen v.toward ∧ (v.cell t i).raise = v.rise

/-- A propagated mark certifies the agreed direction of any two
members in this shoulder. -/
theorem same_marks (m : marked v t) {j : ℕ} (p : i ≤ v.d) (q : j ≤ v.d) :
    agreesAt (v.cell t i) (v.cell t j) := by
  have a := (m j q).1
  exact ⟨by unfold points at a; split at a <;> omega,(m j q).2.trans (m i p).2.symm⟩

/-- On a legal shoulder the finite rear difference is the difference
of consecutive entries of its integrated height profile. -/
theorem beyond (g : slope (line v t) v.d) (p : i < v.d) :
    jump v.rise (v.cell t i).toCell (v.cell t (i+1)).toCell =
      line v t (i+1) - line v t i := by
  apply measured (v.members t i p) (represents_line v t i) (represents_line v t (i+1))
  have e := g i p
  change |line v t (i+1) - line v t i| ≤ 1
  rw [abs_le]
  omega

/-- On a legal shoulder the finite front difference is the difference
of consecutive entries taken in the other order. -/
theorem behind (g : slope (line v t) v.d) (p : i < v.d) :
    jump v.rise (v.cell t (i+1)).toCell (v.cell t i).toCell =
      line v t i - line v t (i+1) := by
  apply measured (reversed (v.members t i p)) (represents_line v t (i+1))
    (represents_line v t i)
  have e := g i p
  change |line v t i - line v t (i+1)| ≤ 1
  rw [abs_le]
  omega

/-- A short mismatch from the low to the high shoulder, or in
the reverse direction with the opposite polarity, is precisely
the local discrepancy. -/
theorem seam_jump (q : contact v w t) (k : w.rise = !v.rise)
    (l : -(s.U:ℤ)+2 ≤ line v t 0 + line w t 0)
    (r : line v t 0 + line w t 0 ≤ -3) :
    jump v.rise (v.cell t 0).toCell (w.cell t 0).toCell =
      -(line v t 0 + line w t 0) := by
  have g := neighbours q
  have e : |2*(timeAt w t 0 - timeAt v t 0)| < s.U := by
    unfold line potential signed height at l r
    rw [k] at l r
    rw [abs_lt]
    cases e : v.rise <;> simp [e] at l r <;> omega
  rw [jump_lift (represents_line v t 0) (represents_line w t 0) (abs_lt.mp e).1
    (abs_lt.mp e).2.le]
  unfold line potential signed
  rw [k]
  cases v.rise <;> simp; omega

end
end Gacs.Paper.Seventeen
