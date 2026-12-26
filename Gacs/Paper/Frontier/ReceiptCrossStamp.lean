module

public import Gacs.Paper.Frontier.ReceiptCrossGoal

/-! A packet used by the current viewer can belong to a capture
strictly before its entry anchor. Its latest supported stamp, not
a pre-entry guard, is enough to roll it back to the price date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

variable {hi t q : Time} {d : Bool} {ink : Ribbon.Ink} {adj : Bool}

theorem payEarly (live : e.u < t) : soon g j e (payAt g j e t) := by
  have pos := (limits j.s.next).2.2.1
  exact ⟨lt_min live (lt_add_of_pos_right _ (by positivity : 0 < j.s.next.low/16)),min_le_right _ _⟩

theorem stampWord {v : Time} {y : ℤ} (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x d y)
    (later : q ∈ Set.Ioo e.u e.v)
    (stamp : Nineteen.last j.r j.h y v q) :
    decoded j.r j.h y q = retained j.r j.h y v := by
  have protected' : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have safe := guardSide g j e wide near
  have il : 0 < (Nineteen.lookback j.s:Time) := by
    have small := (stages j.s).1
    have pos : 0 < j.s.Q := by omega
    have high := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have ok := Twenty.read_prior j.r j.h protected' safe
    ((Twenty.first j.r j.h e.event).1.trans later.1.le)
    (later.2.le.trans e.event.2.2.2) q le_rfl (lt_add_of_pos_right _ il)
  exact Nineteen.at_last j.r j.h j.gridline stamp ok.1 ok.2

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
