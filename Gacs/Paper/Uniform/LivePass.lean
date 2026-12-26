module

public import Gacs.Paper.Uniform.LiveExecute

/-! I → F. Assemble the independent decode–transform–encode
passes, the two votes, and the two terminal display copies.
The same old scalar order determines all three attempts. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Calendar
open Template Access
open Instruction (signal)
open Schedule (branch)
open scoped Classical
noncomputable section
variable {m : ℕ} {r a : Sample → ℕ} (p : Plan)

def inputs (tick : Form m 67 a) :
    Schedule m 82 (fun t =>
      let index := a t / (visit p t).code
      let slot := if index == 1 then Slot.util else Slot.retrieved (index == 2)
      if index == 3 then (visit p t).comp true markedSlot resultSlot (a t%(visit p t).code)
      else (visit p t).comp true slot (Slot.arg index) (a t%(visit p t).code)) := by
  let j := tick.div (fee m p).widen
  let z := tick.mod (fee m p).widen
  let q := (Form.const 2).add (j.same (Form.const 2))
  let s := Form.choose (Flag.yes (j.same (Form.const 1))).widen (Form.const Slot.util) q
  let first := Schedule.comp p true (Form.const markedSlot) (Form.const resultSlot) z
  let load := Schedule.comp p true s (((Form.const 8).add j).widen) z.widen
  exact branch 80 (Flag.yes (j.same (Form.const 3))) first load

def iteration (round : Form m 65 r) (age : Form m 65 a) :
    Schedule m 134 (fun t => (visit p t).pass (signal t) (r t) (a t)) := by
  let u := (age.sub (gap m p).widen).sub (Names.address m).widen
  let x := u.sub (multiple m p 4).widen
  let y := (x.sub (Q m 60).widen).sub (multiple m p 2).widen
  let z := y.sub (drawers m p).widen
  let v := (z.sub (Q m 20).widen).sub (multiple m p 2).widen
  let pack := Schedule.comp p false (Form.const resultSlot) (((Form.const 5).add round).widen) v
  let read := readBack p round z.widen
  let out := branch 86 (z.lt ((Q m 20).widen.add (multiple m p 2)).widen) read pack
  let route := branch 124 (y.lt (drawers m p).widen) (Instruction.fill p y) out
  let post := branch 126 (x.lt ((Q m 60).widen.add (multiple m p 2)).widen)
    (stage p x.widen) route
  let inOrder := branch 128 (u.lt (multiple m p 4).widen) (inputs p u) post
  let marked := branch 130 (age.lt ((gap m p).add (Names.address m).widen).widen)
    Schedule.overlay inOrder
  exact branch 132 (age.lt (gap m p).widen) Schedule.stop marked

def displays (age : Form m 68 a) :
    Schedule m 105 (fun t => (visit p t).displays (a t)) := by
  let right := Test.flag ((Q m 60).widen.le age)
  let index := Form.choose (Flag.yes right) ((total m).sub (Form.const 1)).widen (Form.const 0)
  let slot := (Form.const 13).add right
  let msg := Schedule.copy <| Flight.spreading index slot.widen (Form.const 0)
    (age.mod (Q m 60).widen).widen false
  exact branch 103 (age.lt (Q m 120).widen) msg Schedule.stop

def remainder (age : Form m 65 a) :
    Schedule m 113 (fun t =>
      let v := visit p t
      if a t < v.gap then blank
      else if a t < v.gap+t.s.Q then v.commit (signal t)
      else if a t < 2*v.gap+t.s.Q then blank
      else
        let z := a t-2*v.gap-t.s.Q
        if z < 60*t.s.Q then v.restore (signal t) z
        else v.displays (z-60*t.s.Q)) := by
  let two := (Form.const 2).mul (gap m p)
  let z := (age.sub two.widen).sub (Names.address m).widen
  let out := branch 105 (z.lt (Q m 60).widen) (restore p z) (displays p (z.sub (Q m 60).widen))
  let guard := branch 107 (age.lt (two.add (Names.address m).widen).widen) Schedule.stop out
  let vote := branch 109 (age.lt ((gap m p).add (Names.address m).widen).widen)
    (commit p m) guard
  exact branch 111 (age.lt (gap m p).widen) Schedule.stop vote

def after (m : ℕ) :
    Schedule m 136 (fun t => (visit p t).after (signal t)
      ((current t).head.age-t.s.process-(visit p t).refreshCost)) := by
  let time := (elapsed m).sub (refresh m p).widen
  let length := pass m p
  let endTime := (Form.const 3).mul length
  let stage := iteration p (time.div length.widen) (time.mod length.widen)
  exact branch 134 (time.lt endTime.widen) stage (remainder p (time.sub endTime.widen))

end
end Gacs.Paper.Uniform.Live.Calendar
