module

public import Gacs.Paper.Frontier.ReceiptCoilSource

/-! VERIFIER #4309. Two physically observed offers despite arbitrary old terminal labels, including the very last pitch. -/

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
/-- Start after the last stale mobile rank, including one observation dwell. -/
def levelAt (s : Level) (q : ℤ) (z : Time) := readyAt q z s.high + s.high

/-- The 2000Q clock price from BodyStrip.relativeRise, the 300(Q+L) posting
budget and 54(Q+L) further upper dwells to reach the last slot. -/
def raisedAt (s : Level) (x : Time) := x+2000*(s.Q:Time)*s.high
def ticket (s : Level) (q : ℤ) (x : Time) :=
  offerBy q (raisedAt s x) s.high + 54*(q.toNat:Time)*s.high

def pairBy (s : Level) (q : ℤ) (z : Time) :=
  let act := ticket s q
  act (act (act (levelAt s q z)))

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
