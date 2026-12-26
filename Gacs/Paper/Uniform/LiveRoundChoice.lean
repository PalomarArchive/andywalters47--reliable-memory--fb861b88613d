module

public import Gacs.Paper.Uniform.LiveRoundGoal

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RoundCast
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2000

/-- Two agreeing complete commands win. The same property holds on
their two low bits or just the active flag, even if all other bits differ. -/
theorem decided : VoteGoal := by
  intro a b c
  unfold vote
  split_ifs <;> exact ⟨by intros; omega, by intros; omega, by intros; omega⟩
#print axioms decided

end
end Gacs.Paper.Uniform.Live.RoundCast

