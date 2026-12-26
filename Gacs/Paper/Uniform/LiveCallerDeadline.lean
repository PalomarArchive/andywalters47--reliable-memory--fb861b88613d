module

public import Gacs.Paper.Uniform.LiveCallerKeep

/-! §19.11. The final Process tally is triggered by the actual age, independent of level-specific text, position or the command's operands. The order tag selecting Wipe is kept separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}


open Twenty Parity.Scalar Systematic.ReadBack
variable {v : Visit} {n : ℕ}

def turn (v : Visit) := v.s.process + v.refreshCost + resumeAt v
def due (s : Level) := turn ⟨s,0,305⟩

def choice (b : Bool) (m : Thread) :=
  Live.majority (m (Slot.box 5 b)) (m (Slot.box 6 b)) (m (Slot.box 7 b))

theorem price (paid : calendarFee v.setup ≤ v.s.plan.R) :
    v.s.process + v.s.Q ≤ turn v ∧ turn v < v.s.growing := by
  have cost := v.inTime paid
  have q := (stages v.s).1
  unfold Visit.total at cost
  unfold turn resumeAt commitAt endPass
  omega

theorem begin (v : Visit) : v.s.process+v.s.Q ≤ turn v := by
  unfold turn resumeAt commitAt endPass
  omega

theorem eraseLate (v : Visit) (b : Bool) (paid : turn v ≤ n+1) :
    waits b (v.wipe (n-v.s.process)) := by
  have q := (stages v.s).1
  have k : 0 < (n-v.s.process)/v.s.Q :=
    Nat.div_pos (by unfold turn resumeAt commitAt endPass Visit.passCost at paid;omega) (by omega)
  rw [Visit.wipe]
  rw [ite_eq_right (by simpa only [beq_iff_eq] using k.ne')]
  split
  · exact holdLeg b none (by intro _ h;cases h)
  exact holdIdle b

variable (v : Visit) {x : Face} {word aux : ℕ}
    (member : x.member = true) (germ : x.germ = false)
    (limit : x.age < v.s.growing)
include member germ limit

theorem resultAt (last : x.age+1 = turn v) (alive : word%4 ≠ 1) (b : Bool) :
    Does (v.issue aux x word) b (choice b) := by
  have q := (stages v.s).1
  have time : v.s.process + v.refreshCost ≤ x.age := by unfold turn resumeAt at last;omega
  have ready : v.s.process ≤ x.age := by omega
  have num : x.age-v.s.process-v.refreshCost = commitAt v + (v.s.Q-1) := by
    unfold turn resumeAt at last;omega
  rw [Visit.issue,ite_eq_left (And.intro ready limit),Visit.proc]
  simp only [germ,member,Bool.false_and,Bool.false_eq_true,Bool.not_true,ite_false,
    beq_iff_eq,alive,ite_eq_right (show ¬x.age-v.s.process < v.refreshCost by omega)]
  rw [num,atCommit _ _ (by omega)]
  exact choose _ b

theorem wiping (last : x.age+1 = turn v) (dead : word%4 = 1) (b : Bool) :
    waits b (v.issue aux x word) := by
  have q := (stages v.s).1
  have ready : v.s.process ≤ x.age := by have := begin v;omega
  rw [Visit.issue,ite_eq_left (And.intro ready limit),Visit.proc]
  simp only [germ,member,Bool.false_and,Bool.false_eq_true,Bool.not_true,ite_false,
    beq_iff_eq,dead,ite_true]
  exact eraseLate v b last.ge

theorem remainsAt (later : turn v ≤ x.age) (b : Bool) :
    waits b (v.issue aux x word) := by
  have time : v.s.process + v.refreshCost ≤ x.age := by unfold turn at later;omega
  have ready : v.s.process ≤ x.age := by omega
  rw [Visit.issue,ite_eq_left (And.intro ready limit),Visit.proc]
  simp only [germ,member,Bool.false_and,Bool.false_eq_true,Bool.not_true,ite_false]
  split
  · exact eraseLate _ _ (later.trans (Nat.le_succ _))
  rw [ite_eq_right (by omega : ¬x.age - v.s.process < v.refreshCost)]
  apply Parity.Scalar.after
  unfold turn at later
  omega


end
end Gacs.Paper.Uniform.Live.Caller

