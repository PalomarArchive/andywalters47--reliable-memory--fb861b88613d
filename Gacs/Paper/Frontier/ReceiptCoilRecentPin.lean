module

public import Gacs.Paper.Frontier.ReceiptCoilDuo
public import Gacs.Paper.Frontier.ReceiptCoilLate

/-! VERIFIER #4309. Actual rolling receipts for §§18–19.4 → commonLatch. The receiver and issuer need not share a phase. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
/-- A carrier in service. The initial opening can be arbitrarily far
in the past. There is no demand for any subsequent opening or posting. -/
structure RouteOpen {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi start : Time) : Prop where
  route : Channel.Route a j r f lo hi
  entry : Entry a j r f lo hi
  price : Price a j r f lo hi
  wire : f = .util → Channel.Connected a j r lo hi
  active : ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ u ∈ Set.Icc lo hi,
    ageAt j (r.site i) u < j.s.growing
  quick : ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi
  opened : ∃ z, lo+2*j.s.high ≤ z ∧ z ≤ start ∧
    Channel.row a j r f z (r.q j.s-1)=none

def reportsBy (s : Level) (start : Time) := start+38500*(s.Q:Time)*s.high
def rolling (s : Level) (start : Time) := start+340*(s.Q:Time)*s.high

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
