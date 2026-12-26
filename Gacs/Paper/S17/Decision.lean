module

public import Gacs.Paper.S17.Beam

/-! Lemma 17.2(4) for protected packet runs in §20.
Relate single service decisions in the finite state space to the
monotone repair of each intact side. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {t i : ℕ}

def fracture (v w : Beam s) (t : ℕ) :=
  1 < jump v.rise (v.cell t 0).toCell (w.cell t 0).toCell

/-- The guard at the front is enabled either by a real discrepancy at
the seam or by the common correction sign across an interior link. -/
theorem front_free (m : marked v t) (h : fracture v w t) (p : i < v.d) :
    1 < jump (triple v w t i).center.raise (triple v w t i).center.toCell
      ((triple v w t i).side v.toward).toCell ∨
      agreesAt (triple v w t i).center ((triple v w t i).side v.toward) := by
  rw [(reads v w t i).1]
  cases i with
  | zero =>
    left
    change 1 < jump (v.cell t 0).raise _ _
    rw [(m 0 p.le).2]
    exact h
  | succ i =>
    right
    exact same_marks m p.le (show i ≤ v.d by omega)

/-- At index zero the other shoulder is higher in the chosen
coordinates. Farther back the old front link supplies the test. -/
theorem looks (f : slope (line v t) v.d) (h : fracture v w t) (p : i < v.d) :
    (0 < jump v.rise (v.cell t i).toCell (facing v w t i).toCell) ↔
      i = 0 ∨ line v t i < line v t (i-1) := by
  cases i with
  | zero => exact iff_of_true (lt_trans (by decide) h) (Or.inl rfl)
  | succ i =>
    simp only [facing,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,false_or]
    rw [behind f (i := i) (by omega),sub_pos]

/-- On the actual local input, the repaired rule orders the age step
exactly at the strict minima of the signed heights. -/
theorem orders (q : contact v w t) (m : marked v t) (h : fracture v w t)
    (f : slope (line v t) v.d) (p : i < v.d)
    (d : 1 < (v.depth t i (!v.toward)).val) :
    moves (triple v w t i) (v.depth t i) ↔ fits (line v t) i := by
  have r := reads v w t i
  have a := m i p.le
  have g := m (i+1) p
  have x : ((triple v w t i).center.raise) = v.rise := a.2
  have b : points ((triple v w t i).side (!v.toward)).frozen v.toward :=
    by rw [r.2]; exact g.1
  have y : agreesAt (triple v w t i).center ((triple v w t i).side (!v.toward)) :=
    by rw [r.2]; exact same_marks m p.le p
  have z : |jump (triple v w t i).center.raise (triple v w t i).center.toCell
      ((triple v w t i).side (!v.toward)).toCell| ≤ 1 := by
    rw [r.2,x]
    change |jump v.rise (v.cell t i).toCell (v.cell t (i+1)).toCell| ≤ 1
    rw [beyond f p,abs_le]
    have e := f i p
    omega
  rw [responds a.1 b d (alignment q p) y (front_free m h p) z]
  have g' : (0 < jump (triple v w t i).center.raise (triple v w t i).center.toCell
      ((triple v w t i).side v.toward).toCell) ↔ i = 0 ∨ line v t i < line v t (i-1) := by
    rw [r.1,x]
    exact looks f h p
  have b' : (0 < jump (triple v w t i).center.raise (triple v w t i).center.toCell
      ((triple v w t i).side (!v.toward)).toCell) ↔ line v t i < line v t (i+1) := by
    rw [r.2,x]
    change (0 < jump v.rise (v.cell t i).toCell (v.cell t (i+1)).toCell) ↔ _
    rw [beyond f p,sub_pos]
  refine ⟨fun z => ⟨b'.mp (z _),g'.mp (z _)⟩,?_⟩
  intro l j
  rcases show j = v.toward ∨ j = !v.toward by cases j <;> cases v.toward <;> decide with rfl|rfl
  · exact g'.mpr l.2
  exact b'.mpr l.1

structure Call (v w : Beam s) (t : ℕ) : Prop where
  aligned : contact v w t
  pulses : marked v t
  sameAddr : ∀ i, i ≤ v.d → (v.cell (t+1) i).addr = (v.cell t i).addr
  waiting : ∀ i, i ≤ v.d → i = v.d ∨ v.service t i = false →
    (v.cell (t+1) i).age = (v.cell t i).age
  heard : ∀ i, i < v.d → v.service t i = true → 1 < (v.depth t i (!v.toward)).val ∧
    (v.cell (t+1) i).age = correct (triple v w t i) (v.depth t i)

/-- Arbitrary simultaneous, partial or idle service on the shoulder
implements exactly one abstract step. -/
theorem step (d : Call v w t) (h : fracture v w t) (f : slope (line v t) v.d)
    (p : i ≤ v.d) :
    line v (t+1) i = ripple (line v t) v.d (v.service t) i := by
  by_cases a : i < v.d ∧ v.service t i = true
  · obtain ⟨l,g⟩ := d.heard i a.1 a.2
    have s := written (y := (v.cell (t+1) i).toCell) (triple v w t i)
      (v.depth t i) (d.sameAddr i p) g (d.pulses i p).2 (timeAt v t i)
    rw [orders d.aligned d.pulses h f a.1 l] at s
    unfold ripple
    simp only [a.1,a.2,true_and]
    exact s
  have k : i = v.d ∨ v.service t i = false := by
    by_cases z : i = v.d
    · exact Or.inl z
    exact Or.inr (Bool.eq_false_iff.mpr (fun m => a ⟨by omega,m⟩))
  rw [ripple,ite_eq_right (fun h => a ⟨h.1,h.2.1⟩)]
  simp only [line,timeAt,d.waiting i p k,(offset_zero _ _).mpr rfl,add_zero,
    potential,height,centerDist,d.sameAddr i p]

end
end Gacs.Paper.Seventeen
