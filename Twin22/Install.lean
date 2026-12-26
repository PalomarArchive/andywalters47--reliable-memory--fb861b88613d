module

public import Twin22.Nonmember

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Twin
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}

open Shoulder (digit)
variable {e : j.New} {d : Bool}

theorem lateHold (step : PhysicalRead j.A x q t)
    (old : (j.data x q).kind ≠ .vac) (new : (j.data x t).kind ≠ .vac)
    (mem : (j.data x q).kind ≠ .member)
    (late : Rain.base j.s + 8000*j.s.Q ≤ posAge j x q) (d : Bool) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x t)).narrow (Slot.box Slot.hold d) =
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x q)).narrow (Slot.box Slot.hold d) := by
  let a := Ribbon.receiver305 g
  let y := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x q)
  obtain ⟨aux,adv,cross,cut,⟨faceOld,banked⟩,bits⟩ := exactPorts a step.called old new
  have head : y.center.head = Live.face (j.data x q) (Caller.bank a.frame j.n (j.h x q)).fresh := faceOld
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have k : Slot.box Slot.hold d < Live.Ribbon.count := by cases d <;> decide
  refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.hold d)) banked))
  change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
  have m : y.center.head.member = false := by rw [head];exact decide_eq_false mem
  have eq : y.center.head.age = posAge j x q := by rw [head];rfl
  let vis : Visit := ⟨j.s,y.center.head.addr,cfg.setup⟩
  have inactive : Rain.due vis y.center.head = false := by
    unfold Rain.due
    have off : ¬(Rain.base vis.s ≤ y.center.head.age ∧
        y.center.head.age < Rain.base vis.s + 8000*vis.s.Q) :=
      fun h => (eq.symm ▸ late : Rain.base j.s + 8000*j.s.Q ≤ y.center.head.age).not_gt h.2
    rw [decide_eq_false off,Bool.and_false]
  have funds : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s a.margins.smallGap
  have done : j.s.process + Start.LiftSlot.elapsed vis ≤ y.center.head.age :=
    (after a.scale funds vis rfl rfl).trans (eq.symm ▸ late)
  exact finishing (s:=j.s) (x:=y) cfg cross adv rfl m inactive done d

private theorem terminalRange (s : Level) (positive : 0 < s.Q) {k : ℕ}
    (age : k+1 = finishAge s) : Rain.verdict s ≤ k ∧ k < finishAge s := by
  unfold Rain.verdict Rain.width finishAge at *
  omega

private theorem lateAge (s : Level) (_positive : 0 < s.Q) {k : ℕ}
    (age : finishAge s ≤ Rain.clock s k) : Rain.base s + 8000*s.Q ≤ k := by
  unfold Rain.clock finishAge at age
  omega

/-- This is an equality of the two destinations of the deployed
    instruction, independent of the old values and mask. -/
theorem sameVote (s : Level) (x : Ten.Input View) (d : Bool) :
    Rain.cast s x (Slot.box Slot.hold d) = Rain.cast s x (Slot.box Slot.util d) :=
  (Rain.voteHold s x d).trans (Rain.vote s x d).symm

/-- At the physical print call the two destinations agree. Keep that
    equality through the actual dwell and call sequence up to w. This
    does not require a mask, an uninjured symbol or correct vote contents. -/
theorem installed
    (row : Studio j o u w dye) (site : i < j.s.Q) (d : Bool) :
    digit j (pitch j o i) w Slot.hold d = digit j (pitch j o i) w Slot.util d := by
  let A := Ribbon.receiver305 g
  have after : Rain.base j.s < finishAge j.s := by unfold finishAge; omega
  obtain ⟨turn,q,first,event,age⟩ := cut A j row i site (finishAge j.s) after le_rfl
  have positive : 0 < j.s.Q := by omega
  obtain ⟨early,high⟩ := terminalRange j.s positive (k:=tickAt j (pitch j o i) q) age
  obtain ⟨_,_,out⟩ := tally A j row i site q _ first.le turn.2.1 event early high
  let t := face (a:=A) j o u w i (finishAge j.s)
  have gate : tickAt j (pitch j o i) t = finishAge j.s := turn.2.2.1
  let P := fun tape : Thread => tape (Slot.box Slot.hold d) = tape (Slot.box Slot.util d)
  refine preserve A j row i site t w turn.1.le turn.2.1 le_rfl
    (after.le.trans gate.ge) P ?_ ?_
  · unfold P t
    rw [out]
    exact sameVote _ _ _
  intro v r start later finish call eq
  have paid := minAge (a:=A) row site turn.1.le later finish call
  have due : Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) v := by
    exact lateAge j.s positive (gate.ge.trans paid)
  have old := (row.live v ⟨start,call.before.le.trans finish⟩ i site).1
  have new := (row.live r ⟨start.trans call.before.le,finish⟩ i site).1
  exact (lateHold call old.live.1 new.live.1 old.former due d).trans
    (eq.trans (Glass.retain A j call new.live (.inl ⟨old.former,due⟩) d).symm)

end
end Gacs.Paper.Frontier.Cradle.Glass.Twin
