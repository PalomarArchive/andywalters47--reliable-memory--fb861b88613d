module

public import Gacs.Paper.Frontier.WorkBandHue

/-! One member that survives from the capture fixes the color of the row at every later moment of its life. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Desk Template Live.Parity
open Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3200
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {u v t : Time} {i : ℕ}

theorem hue_from (ink : Desk.inkAt j.s < j.s.Q) (on : i < j.s.Q) (row : Thirteen.full (stateRow j.r j.h o t))
    (life : MemberRun j.A (point j o i) u v) (time : t ∈ Set.Icc u v) :
    rowHue j o t = (j.markAt (point j o i) u).color :=
  ((same_color row.1 ink).trans (same_color row.1 on).symm).trans (run_hue (life.during le_rfl time.1 time.2))

theorem hue_kept (ink : Desk.inkAt j.s < j.s.Q) (on : i < j.s.Q)
    (first : Thirteen.full (stateRow j.r j.h o u)) (row : Thirteen.full (stateRow j.r j.h o t))
    (life : MemberRun j.A (point j o i) u v) (time : t ∈ Set.Icc u v) : rowHue j o t = rowHue j o u :=
  (hue_from ink on row life time).trans (hue_from ink on first life ⟨le_rfl,time.1.trans time.2⟩).symm

end
end Gacs.Paper.Frontier.WorkBand
