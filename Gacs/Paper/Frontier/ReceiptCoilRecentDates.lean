module

public import Gacs.Paper.Frontier.ReceiptCoilRecentPin

/-! §18.4. The rolling contact budget is expressed in upper dwells. Pay for the full width of a single external arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
def sideJump (s : Level) (x : Time) := x+12000*(s.Q:Time)*s.high
def sideTurn (s : Level) (x : Time) := x+12720*(s.Q:Time)*s.high

theorem atBoundary (s : Level) (w : Time) :
    sideTurn s (sideTurn s (sideTurn s (rolling s w))) = reportsBy s w := by
  unfold sideTurn rolling reportsBy
  ring

theorem clearPaid (s : Level) (r : Line) (w : Time) (short : r.L ≤ s.Q) :
    levelAt s (r.q s) (nextBy (r.q s) (w+s.high) s.high) ≤ rolling s w := by
  have room : ((r.q s).toNat:Time) ≤ 2*(s.Q:Time) := by
    exact_mod_cast (show (r.q s).toNat ≤ 2*s.Q by unfold Line.q;omega)
  have size : (1:Time) ≤ s.Q := by
    exact_mod_cast (show 1≤s.Q by have := (stages s).1;omega)
  have space : s.high ≤ (s.Q:Time)*s.high := by
    simpa using mul_le_mul_of_nonneg_right size (zero_le : (0:Time) ≤ s.high)
  calc
    _ = w+168*((r.q s).toNat:Time)*s.high+s.high+s.high := by
      unfold levelAt readyAt nextBy
      ring
    _ ≤ w+168*(2*(s.Q:Time))*s.high+s.Q*s.high+s.Q*s.high := by gcongr
    _ = w+338*(s.Q:Time)*s.high := by ring
    _ ≤ _ := by unfold rolling;gcongr;norm_num

theorem turnPaid (s : Level) (r : Line) {x y : Time} (short : r.L ≤ s.Q)
    (jump : raisedAt s y ≤ sideJump s x) : ticket s (r.q s) y ≤ sideTurn s x := by
  have room : ((r.q s).toNat:Time) ≤ 2*(s.Q:Time) := by
    exact_mod_cast (show (r.q s).toNat ≤ 2*s.Q by unfold Line.q;omega)
  calc
    _ ≤ sideJump s x + 300*(2*(s.Q:Time))*s.high + 54*(2*(s.Q:Time))*s.high := by
      unfold ticket offerBy
      gcongr
    _ = x+12708*(s.Q:Time)*s.high := by unfold sideJump;ring
    _ ≤ _ := by unfold sideTurn;gcongr;norm_num

theorem inWindow (s : Level) (x : Time) :
    sideJump s x ≤ sideTurn s x := by unfold sideJump sideTurn;gcongr;norm_num

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
