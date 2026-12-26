module

public import Gacs.Paper.Frontier.CrossingTimer

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
set_option linter.unusedSectionVars false
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open Live.TailRails
variable {s : Level} {I : Ten.Input View} {cfg : Live.Config}
  (member : I.center.head.member = true) (germ : I.center.head.germ = false)
  (mode : cfg.mode = .guarded) (setup : cfg.setup = 305)
include member germ mode setup

/-- After the protected interval, only the commit can write Hold. The
display and retrieval legs are still run, including their courier stamps. -/
theorem ending (march b : Bool) (kept : I.center.old.votes.order % 4 ≠ 1)
    (l : commitAt s ≤ I.center.head.age) (r : I.center.head.age < s.growing) :
    life s I.center.head.age b I.center.old.narrow (result s cfg I march) := by
  let v := station s I cfg
  let c := Live.symbol s cfg.upperUtility I.center.old.votes.order
  let d := I.center.head.age - s.process - v.refreshCost
  have eq : commitAt s = Protection.endAt v := (dates v setup).2.1
  have close : Protection.endAt v ≤ I.center.head.age := eq.ge.trans l
  have off : ¬(Protection.begin v ≤ I.center.head.age ∧ I.center.head.age < Protection.endAt v) :=
    fun h => close.not_gt h.2
  have ready : s.process + v.refreshCost + (3*v.passCost+v.gap) = commitAt s := eq.symm
  have starts : s.process ≤ I.center.head.age := by omega
  have next : ¬ I.center.head.age - s.process < v.refreshCost := by omega
  have done : 3*v.passCost + v.gap ≤ d := by unfold d;omega
  have atJob : v.issue cfg.upperUtility I.center.head I.center.old.votes.order = v.after c d := by
    rw [Live.Visit.issue,ite_eq_left (show v.s.process ≤ I.center.head.age ∧
      I.center.head.age < v.s.growing from ⟨starts,r⟩),Live.Visit.proc]
    simp only [germ,Bool.false_and,Bool.false_eq_true,ite_false,member,Bool.not_true,
      beq_iff_eq,ite_eq_right kept]
    rw [ite_eq_right (show ¬ I.center.head.age-v.s.process < v.refreshCost from next)]
    rfl
  have range := relative s
  unfold life
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right l.not_gt]
  have total : v.s.Q = s.Q := rfl
  split
  next work =>
    unfold doneAt at work
    have action := atJob.trans (TailRails.paid v c d done (by unfold d;omega))
    rw [exposed member mode starts off action rfl]
    exact ⟨commitStable v c I march b,commitBit v c I march b⟩
  next late =>
    unfold doneAt at late
    have e := TailRails.late v c d (by unfold d;omega)
    rw [exposed member mode starts off atJob e.1]
    exact e.2 I march b

/-- The leave order keeps Hold. The codec and both combination windows
are still present and must be shown to preserve it. -/
theorem reset {d : ℕ} (ok : Height.Scale s.plan d) (pitch : I.center.head.addr.toNat < s.Q)
    (march b : Bool) (gone : I.center.old.votes.order % 4 = 1)
    (l : s.process ≤ I.center.head.age) (r : I.center.head.age < s.growing) :
    held (result s cfg I march) b = held I.center.old.narrow b := by
  let v := station s I cfg
  by_cases on : Protection.begin v ≤ I.center.head.age ∧ I.center.head.age < Protection.endAt v
  · rw [protectedRow member on.1 on.2]
    exact untouched I b (quietBranch v ok pitch _ _ b)
  have job : v.issue cfg.upperUtility I.center.head I.center.old.votes.order =
      v.wipe (I.center.head.age - s.process) := by
    rw [Live.Visit.issue,ite_eq_left (show v.s.process ≤ I.center.head.age ∧
      I.center.head.age < v.s.growing from ⟨l,r⟩),Live.Visit.proc]
    simp only [germ,Bool.false_and,Bool.false_eq_true,ite_false,member,Bool.not_true,
      beq_iff_eq,gone,ite_true]
    rfl
  have free (t : ℕ) : (v.wipe t).pending = none := by
    rw [Live.Visit.wipe]; split_ifs <;> rfl
  rw [exposed member mode l on job (free _)]
  exact wiped v (I.center.head.age - s.process) I march b

end
end Gacs.Paper.Frontier.WorkBand.Crossing
