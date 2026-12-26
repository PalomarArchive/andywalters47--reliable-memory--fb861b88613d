module

public import Gacs.Paper.Uniform.LiveStages

/-! I → F. Legalize the three old arguments twice in
the first repetition, then prepare the actual arguments
and two adjacent-port bits in every repetition. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Calendar
open Template Access
open Schedule (branch comp)
open scoped Classical
noncomputable section

variable {m : ℕ} (p : Plan) {s t r : Sample → ℕ}

def legalize (src : Form m 76 s) (age : Form m 76 t) :
    Schedule m 88 (fun x => (visit p x).legalize (s x) (t x)) := by
  let n := age.div (budget m p).widen
  let i := age.mod (budget m p).widen
  let time := i.sub (gap m p).widen
  let a := comp p true src.widen (Form.const Slot.decoded) time
  let b := comp p false (Form.const Slot.decoded)
    (((Form.const 19).add n).widen (e := 79)) (time.sub (fee m p).widen)
  let choose := branch 80 (i.lt ((gap m p).add (fee m p)).widen) a b
  let wait := branch 82 (i.lt (gap m p).widen) Schedule.stop choose
  exact branch 86 ((Form.const 3).le n) (Schedule.vote src (Slot.check 0)) wait

/-- The flag votes of the idle quarter. -/
def flags (tick : Form m 64 t) :
    Schedule m 88 (fun x => (visit p x).flags (t x)) := by
  let w := (gap m p).add (fee m p)
  let n := (tick.div w.widen).widen (e := 72)
  let i := tick.mod w.widen
  let side := (Test.flag ((Form.const 4).le n)).widen (e := 76)
  let time := (i.sub (gap m p).widen).widen (e := 76)
  let k := n.mod (Form.const 4)
  let last := Schedule.flagTally p side time
  let one := Schedule.flagVote p side (k.widen (e := 76)) time
  let job := branch 78 (Flag.yes (k.same (Form.const 3))) last one
  let wait := branch 80 (i.lt (gap m p).widen) Schedule.stop job
  let all := branch 82 ((Form.const 8).le n) Schedule.stop wait
  exact (all.widen (e := 88)).rename (by
    intro x
    unfold Visit.flags
    simp only [beq_iff_eq])

def prepare (stage : Form m 65 r) (tick : Form m 65 t) :
    Schedule m 90 (fun x => (visit p x).prepare (r x) (t x)) := by
  let first := (Form.const 6).mul (legal m p)
  let idx := tick.div ((Form.const 2).mul (legal m p)).widen
  let one := idx.same (Form.const 1)
  let src := Form.choose (Flag.yes (idx.same (Form.const 2))).widen
    (Form.const Slot.util) ((Form.const 2).add one)
  let start := legalize p (src.widen (e := 76)) ((tick.mod (legal m p).widen).widen (e := 76))
  let atFirst := stage.same (Form.const 0)
  let enable := Flag.both atFirst (Test.flag (tick.lt first.widen)).widen
  let prior := Form.choose (Flag.yes atFirst) first.widen (Form.const 0)
  let tm := tick.widen.sub prior
  let n := tm.div (fee m p).widen
  let i := tm.mod (fee m p).widen
  let middle := comp p true (Form.const Slot.util) (Form.const (Slot.arg 1)) i
  let side := Test.flag ((Form.const 3).le n)
  let argument := Form.choose (Flag.yes side) (Form.const 2) (Form.const 0)
  let out := comp p true (((Form.const 2).add side).widen (e := 79))
    ((Form.const 8).add argument) i.widen
  let adjacent := Schedule.adj p side i.widen
  let pick := branch 79 (Flag.yes ((n.mod (Form.const 2)).same (Form.const 1))) out adjacent
  let endAt := branch 81 ((Form.const 5).le n) Schedule.stop pick
  let read := branch 83 (Flag.yes (n.same (Form.const 0))) middle endAt
  exact branch 88 (Flag.yes enable) start read

end
end Gacs.Paper.Uniform.Live.Calendar
