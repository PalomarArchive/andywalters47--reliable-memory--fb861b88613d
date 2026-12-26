module

public import Gacs.Paper.Frontier.DepositMajority

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.Task} {s : Level}


private theorem finalRail {K : ℕ} (A : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (J : Stage A.design δ) (o : ℤ) (date : Time) :
    (packet A J).read (Nineteen.block J.s J.L J.h o date) =
      rail A J o date Slot.util := by
  unfold rail
  rw [← Height.width J.s A.scale]
  rfl


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit

