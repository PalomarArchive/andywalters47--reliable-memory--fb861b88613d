module

public import Gacs.Paper.Uniform.LivePhases

/-! I → F. Packet calendar of §19.7. An Update reads the
three indexed old packets before its identity transformation.
The two parity ribbons, decode and encode calls use the
actual spread width and independent indices. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Calendar
open Template Access
open Schedule (branch)
open scoped Classical
noncomputable section

variable {m : ℕ} (p : Plan) {r u n : Sample → ℕ}

def slice (update : Bool) (stage : Form m 67 r) (tick : Form m 67 u) :
    Schedule m 84 (fun t => (visit p t).slice update (r t) (u t)) := by
  let z := tick.sub (gap m p).widen
  let j := z.div (multiple m p 2).widen
  let offset := j.mul (length m).widen
  let src := TapeName.bank ((Form.const 22).add j) offset
  let dest := TapeName.bank ((Form.const 25).add j) offset
  let read := Schedule.payload p true src dest ((z.mod (multiple m p 2).widen).widen)
  let put := TapeName.full ((Form.const 19).add stage)
  let start := z.sub (multiple m p 6).widen
  let finish := Schedule.payload p false
    (TapeName.bank (Form.const (Slot.plUpdate 1)) ((length m).widen (e := 70)))
    (TapeName.bank (((Form.const 19).add stage).widen (e := 70)) ((length m).widen))
    (start.sub (length m).widen)
  let paid := branch 74 (z.lt ((multiple m p 6).widen.add (length m)).widen)
    Schedule.stop finish
  let next := branch 76 (z.lt (multiple m p 6).widen) read paid
  let repair := Schedule.payload p true (TapeName.fixed (whole Slot.refresh))
    (TapeName.fixed (whole Slot.decoded)) z
  let fix := Schedule.payload p false (TapeName.fixed (whole Slot.decoded))
    (put.widen (e := 69)) (z.sub (multiple m p 2).widen)
  let refresh := branch 73 (z.lt (multiple m p 2).widen) repair fix
  cases update
  · exact branch 82 (tick.lt (gap m p).widen) Schedule.stop refresh
  exact branch 82 (tick.lt (gap m p).widen) Schedule.stop next

def putFirst (age : Form m 63 u) :
    Schedule m 96 (fun t => (visit p t).putFirst (u t)) := by
  let left := Schedule.copy <| Flight.both (Form.const (Slot.received false))
    (Form.const (Slot.toUpdate 0)) (Form.const 0) (Form.const 0) (length m).widen age
  let right := Schedule.copy <| Flight.spreading (Form.const 0) (Form.const (Slot.toUpdate 1))
    ((length m).widen (e := 64)) (age.sub (Q m 40).widen) false
  exact branch 94 (age.lt (Q m 40).widen) left right

def nextSlice (i : Form m 65 n) (age : Form m 65 u) :
    Schedule m 98 (fun t => (visit p t).nextSlice (n t) (u t)) := by
  let j := i.add (Form.const 1)
  let loc := (Form.const 2).mul (length m)
  let left := Schedule.copy <| Flight.spreading j (Form.const (Slot.toUpdate 2)) loc.widen
    age.widen false
  let right := Schedule.copy <| Flight.both (Form.const (Slot.received true))
    (Form.const (Slot.toUpdate 2)) (Form.const 0) loc.widen (length m).widen age
  let shift := branch 88 (age.lt (Q m 40).widen) right Schedule.stop
  exact branch 96 (j.lt (total m).widen) left shift

def slide (i : Form m 65 n) (age : Form m 68 u) :
    Schedule m 96 (fun t => (visit p t).slide (n t) (u t)) := by
  let k := age.div (Q m 40).widen
  let l := k.add (Form.const 1)
  let x := l.mul (length m).widen
  let y := k.mul (length m).widen
  let move := Schedule.copy <| Flight.both ((Form.const 22).add l)
    (((Form.const 22).add k).widen) x y.widen (length m).widen
    (age.mod (Q m 40).widen).widen
  exact branch 94 ((total m).widen.le (i.add (Form.const 1))) Schedule.stop move

end
end Gacs.Paper.Uniform.Live.Calendar
