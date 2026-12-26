module

public import Gacs.Paper.Frontier.ReceiptActualGoal

/-! Derive the physical observation agenda and the individual
closing calls from the late closed-register test. -/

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

variable {hi cut : Time} {i : ℕ}

private theorem deadlineCost (s : Level) (room : 400000000 ≤ s.plan.R) :
    Live.margin s ≤ deadline s ∧ deadline s + 4*s.Q ≤ s.compute := by
  have bound := (Post.space s room).2.2
  unfold Post.limit at bound
  unfold deadline
  omega

theorem paidBlock (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2)) :
    ∃ t, lateBlock g j e hi t := by
  have bound := deadlineCost j.s b.room
  exact Reopen.agenda (Ribbon.receiver305 g) j b (Ribbon.room1024 g) (deadline j.s)
    bound.1 bound.2

theorem permits (on : i < j.s.Q) (paid : lateBlock g j e hi cut)
    (closed : (Post.memory j e.x i cut).latch.receiving = false) :
    Post.Gate j e.x (seedAt j.s e.u) hi i cut :=
  ⟨⟨le_self_add.trans paid.1.warm,paid.1.last⟩,fun k on => (paid.1.inside k on).2,closed,fun big =>
      (Post.afterMargin paid.1.margin big).trans ((Nat.le_succ _).trans_lt (paid.1.inside i on).1)⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
