module

public import Gacs.Paper.Uniform.LiveSlice

/-! I → F. Literal round arithmetic for Refresh and
Update. The enclosing cycle is the same under either
branch, including a malformed command's local branch. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Calendar
open Template Access
open Schedule (branch)
open scoped Classical
noncomputable section

variable {m : ℕ} (p : Plan) {n u : Sample → ℕ}

def onePacket (update : Bool) (i : Form m 65 n) (age : Form m 65 u) :
    Schedule m 106 (fun t => (visit p t).onePacket update (n t) (u t)) := by
  let target := if update then Slot.updated else Slot.refresh
  let intro : Schedule m 98 (fun t => if update then (visit p t).nextSlice (n t) (u t)
      else Live.copy (Live.spread t.s (n t) Slot.refresh 0 (u t) false)) := by
    cases update
    · exact (Schedule.copy <| Flight.spreading i (Form.const Slot.refresh) (Form.const 0)
        age false).widen
    exact nextSlice p i age
  let time := age.sub (Q m 60).widen
  let w := run m p update
  let three := (Form.const 3).mul w
  let rounds := slice p update (time.div w.widen) (time.mod w.widen)
  let vote := Schedule.vote (m := m) (d := 0) (Form.const target) (Slot.check 0)
  let tail := time.sub three.widen
  let old : Form m 68 (fun t => if update then Live.span t.s else 0) := by
    cases update
    · exact Form.const 0
    exact (length m).widen
  let back := Schedule.copy <| Flight.spreading (i.widen (e := 68))
    (Form.const target) old (tail.sub (Names.address m).widen) true
  let cont : Schedule m 96 (fun t => if update then (visit p t).slide (n t)
      (u t-60*t.s.Q-3*(visit p t).runSlice update-61*t.s.Q) else blank) := by
    cases update
    · exact Schedule.idle
    exact slide p i (tail.sub (Q m 61).widen)
  let move := branch 98 (time.lt (three.add (Q m 61).widen).widen) back cont
  let last := branch 100 (time.lt (three.add (Names.address m).widen).widen) vote move
  let main := branch 102 (time.lt three.widen) rounds last
  exact branch 104 (age.lt (Q m 60).widen) intro main

def repair (m : ℕ) (update : Bool) :
    Schedule m 110 (fun t => (visit p t).repair update ((current t).head.age-t.s.process)) := by
  let age := elapsed m
  let first : Schedule m 96 (fun t => if update then
        (visit p t).putFirst ((current t).head.age-t.s.process) else blank) := by
    cases update
    · exact Schedule.idle
    exact putFirst p age
  let time := age.sub (Q m 100).widen
  let i := time.div (cycle m p true).widen
  let j := time.mod (cycle m p true).widen
  let stop := Test.either ((total m).widen.le i) ((cycle m p update).widen.le j)
  let seq := branch 106 stop Schedule.stop (onePacket p update i j)
  exact branch 108 (age.lt (Q m 100).widen) first seq

def reload (m : ℕ) :
    Schedule m 112 (fun t => (visit p t).repair ((current t).old.votes.order%4 == 3)
      ((current t).head.age-t.s.process)) :=
  let tag := ((oldOrder m).mod (Form.const 4)).same (Form.const 3)
  (branch 110 (Flag.yes tag) (repair p m true) (repair p m false)).rename (by
    intro t
    cases ((current t).old.votes.order%4 == 3) <;> rfl)

end
end Gacs.Paper.Uniform.Live.Calendar
