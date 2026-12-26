module

public import Gacs.Paper.Frontier.WorkBandTogether
public import Gacs.Paper.Frontier.WorkBandDirect
public import Gacs.Paper.Frontier.Receiver
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §20.2. A single simultaneous logical input read in the first sixteenth of the lower bound on the upper dwell. The right switch and its timing are consequences of the existing clear-pair estimate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)
  (e : j.Task) {hi t : Time}

def momentInput (t : Time) :=
  Ten.neighborhood j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x

def soon (t : Time) := e.u < t ∧ t ≤ e.u+j.s.next.low/16

theorem earlyTime (init : j.startBirth) (dry : e.clearWork) (stamp : soon goal j e t) :
    t+j.s.next.low/4 ≤ e.v ∧ t < e.v := by
  have c : j.s.next.low/16+j.s.next.low/4 ≤ j.s.next.low := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [NNReal.coe_nonneg j.s.next.low]
  have left : t+j.s.next.low/4 ≤ e.v := by
    calc
      _ ≤ e.u+j.s.next.low/16+j.s.next.low/4 := add_le_add_left stamp.2 _
      _ ≤ e.u+j.s.next.low := by rw [add_assoc];exact add_le_add_right c _
      _ ≤ e.v := minimum j e (Assembly.receiver.room goal) init dry
  have pos := (limits j.s.next).2.2.1
  exact ⟨left,(lt_add_of_pos_right _ (by positivity : 0 < j.s.next.low/4)).trans_le left⟩

theorem momentClean (time : t ∈ Set.Ico e.u e.v) :
    Ten.clean j.U.L (momentInput goal j e t) := by
  constructor
  · change decoded j.r j.h e.x t ∉ j.U.L.bad
    rw [beforeNext j e time]
    exact fun hit => e.event.2.1 (j.U.L.holes hit)
  intro d
  change (Ten.port j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x d).1 ∉ j.U.L.bad
  unfold Ten.port
  split
  · rename_i hit
    exact fun bad => hit.choose_spec.2.1 (j.U.L.holes bad)
  exact j.r.tracks.vacancy

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

