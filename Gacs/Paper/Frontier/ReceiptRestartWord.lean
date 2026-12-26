module

public import Gacs.Paper.Frontier.ReceiptRestartGoal

/-! A full clean work period with arbitrary incoming ports restores
both the local receiver schedule and the exact stored code, when
the physically computed centre survives. -/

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


theorem watchedFits {i : ℕ} (mark : Preserve.watched j i) : i < j.s.Q := by
  rcases mark with ⟨bit,used⟩|⟨p,rfl⟩
  · exact Post.fits (Ribbon.receiver305 g).scale used
  exact Post.pitchFits (Ribbon.receiver305 g) j p

theorem beforeTrial (prep : Reopen.PreparedAt (Ribbon.receiver305 g) j e.x (seedAt j.s e.u)) :
    allReady g j e := by
  have cost : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ (Ribbon.room1024 g)
  intro i mark
  apply Post.quietStart
  intro d
  refine (Nat.add_le_add_right (show ( (Post.memory j e.x i (seedAt j.s e.u)).latch.port d).atAge ≤ 3*j.s.Q from (prep i (watchedFits g j mark)).2 d) (Live.quiet j.s)).trans ?_
  unfold Live.quiet
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
