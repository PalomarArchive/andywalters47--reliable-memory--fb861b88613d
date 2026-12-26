module

public import Gacs.Paper.Frontier.HueBarrier
public import Gacs.Paper.Frontier.CradleSource
public import Gacs.Paper.Frontier.CaptureHue

/-! #7031–32. Integration at the input to LocalInk.
For a birth covered by the task's guard, the displayed color is the
color of pitch zero on the captured row. This holds directly on the
color installation, regardless of how any raw header was written.
The only additional origin obligation here is Barrier. The initial
and evaluated inputs are explicit, so no Frontier or LocalInk is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem header_of_capture (g : Goal) (R : Rise (Assembly.receiver.design g) g.val)
    (run : Stage.evaluated Assembly.receiver g (lower R)) : Header R := by
  intro o b near date birth _
  obtain ⟨cap, _,read⟩ := Cradle.Splice.actual R run near date birth
  have word := read.trans (Nineteen.raw_at (lower R).r (lower R).h (lower R).gridline cap)
  have pos : 0 < (lower R).s.Q := by have := (stages (lower R).s).1; omega
  exact (WorkBand.captured_hue (Ribbon.receiver305 g) (lower R) (i := 0) birth.1 cap word pos).symm

theorem local_ink_of_barrier (g : Goal) (R : Rise (Assembly.receiver.design g) g.val)
    (init : (lower R).startBirth) (run : Stage.evaluated Assembly.receiver g (lower R))
    (barrier : Barrier R) : FirstHue.LocalInk R :=
  local_ink g R init run barrier (header_of_capture g R run)

#print axioms header_of_capture
#print axioms local_ink_of_barrier
end
end Gacs.Paper.Frontier.Cradle.Splice
