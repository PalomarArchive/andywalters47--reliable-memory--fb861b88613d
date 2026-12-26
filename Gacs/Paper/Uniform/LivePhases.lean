module

public import Gacs.Paper.Uniform.LivePrepare

/-! I → F. Resolve the three Compute windows and the
nonmember and erasure cases. The random correction is
requested only once. A wipe writes one local payload
index at a time. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Calendar
open Template Access
open Schedule (branch)
open scoped Classical
noncomputable section

variable (m : ℕ) (p : Plan)

def compute : Schedule m 96 (fun t => (visit p t).compute (now t)) := by
  let c := Access.tick m
  let u := Access.unit m
  let start := ((Form.const 3).mul u).add (Form.const 2)
  let finish := start.add (fee m p).widen
  let last := start.add (multiple m p 2).widen
  let result := Schedule.encode p .result .cpt ((Form.const 5).add (Access.round m))
    (c.sub start.widen)
  let rnd := Schedule.encode p .random .rand (Form.const (Slot.work 15)) (c.sub finish.widen)
  let a := Test.both (start.widen.le c) (c.lt finish.widen)
  let b := Test.both (finish.widen.le c) (c.lt last.widen)
  let condition := Flag.both (third m) (Test.flag b)
  let correction := branch 69 (Flag.yes condition) rnd Schedule.stop
  let seq := branch 71 a result correction
  let setup := prepare p (Access.round m).widen (c.sub u.widen)
  let need := branch 90 (c.lt ((Form.const 2).mul u).widen) setup seq
  let early : Schedule m 90 (fun t =>
      if (now t).round = 0 then (visit p t).flags (now t).tick else blank) :=
    (branch 88 (Flag.yes ((Access.round m).same (Form.const 0))) (flags p c) Schedule.stop).rename (by
      intro t
      simp only [beq_iff_eq])
  let idle := branch 92 (c.lt u.widen) early need
  let skip := Flag.either (Flag.neg (computing m)) (Test.flag ((Form.const 3).le (Access.round m)))
  exact branch 94 (Flag.yes skip) Schedule.stop idle

def wipe : Schedule m 72 (fun t => (visit p t).wipe ((current t).head.age - t.s.process)) := by
  let first : Schedule m 1 (fun _ => assign (fun o =>
      (o.constant Slot.buffer false).constant Slot.redun false)) :=
    Schedule.act (f := fun _ o =>
      (o.constant Slot.buffer false).constant Slot.redun false)
      ⟨(Wiring.clear.fill Slot.buffer false).fill Slot.redun false,by
        intro t o
        rw [patch_fill,patch_fill,patch_nil]⟩
  let i := (elapsed m).div (Names.address m).widen
  let seq := Schedule.act (f := fun t o =>
    {o with get := some (((current t).head.age - t.s.process) / t.s.Q - 1,low Slot.buffer)})
      (m := m) (d := 64)
      ⟨Wiring.clear.read (i.sub (Form.const 1)) (Form.const (low Slot.buffer)),by intro t o; rfl⟩
  let k := branch 68 (i.le (Names.members m).widen) seq Schedule.stop
  exact branch 70 (Flag.yes (i.same (Form.const 0))) first k

def lift : Schedule m 105 (fun t => (visit p t).lift ((current t).head.age - t.s.process)) := by
  let period := (Q m 120).widen.add (multiple m p 2)
  let i := (elapsed m).div period.widen
  let z := (elapsed m).mod period.widen
  let deb := z.sub (Q m 60).widen
  let first := Schedule.copy <| Flight.spreading i (Form.const Slot.decoded)
    (Form.const 0) z false true
  let second := Schedule.payload p false (TapeName.fixed (whole Slot.decoded))
    (TapeName.fixed (whole Slot.updated)) deb
  let last := Schedule.copy <| Flight.spreading (i.widen (e := 66))
    (Form.const Slot.updated) (Form.const 0) (deb.sub (multiple m p 2).widen) true
  let tail := branch 96 (z.lt ((Q m 60).widen.add (multiple m p 2)).widen) second last
  let packet := branch 98 (z.lt (Q m 60).widen) first tail
  let color := Flag.both (i.same (total m).widen) (Test.flag (z.lt (fee m p).widen)).widen
  let call := Schedule.encode p .color .color (Form.const Slot.util) z
  let final := branch 69 (Flag.yes color) call Schedule.stop
  exact (branch 100 (i.lt (total m).widen) packet final).widen

end
end Gacs.Paper.Uniform.Live.Calendar
