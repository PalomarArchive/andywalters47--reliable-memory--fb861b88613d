module

public import Gacs.Paper.Frontier.ReceiptCoilAcross
public import Gacs.Paper.Gap15.ClockFinishGrid

/-! VERIFIER #4309. Pin for the real active acknowledgement timer after an observed leading opening. -/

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
/-- §§18.1,18.4→19.4→Frontier.commonLatch. Extend the actual
two-Q acknowledgment lease from a single opening to every later
active test. In particular no assumed recent time, expiry or progress
of a stamp after z enters the hypotheses. An acknowledged blank rear
with a nonfinal stamp must still be in the short launching sweep.

Eight local inputs. Tested path, coherent entry, initial paid prefix
ending at a dated opening, connected utility if used, warm donor strip,
alignment of sender bank to that strip, active sender ages, Quick if not
at the floor. The prefix can be supplied independently on a short entry.
The field needs the first opening itself, activation or a silence on
both sides, valid votes and one common physical observation date. -/
def FeeTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo z hi : Time),
    Channel.Route a j r f lo hi → Entry a j r f lo hi →
    (lo + 2*j.s.high ≤ z ∧ z ≤ hi ∧ Channel.row a j r f z (r.q j.s-1) = none ∧
      Price a j r f lo z) →
    (f = .util → Channel.Connected a j r lo hi) →
    ∀ {src : ℤ} {s₀ : Time} {sp : ℕ},
    j.BodyStrip src s₀ hi sp → EarlyStrip.margin j s₀ ≤ lo →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s →
      ∃ m < j.s.Q, r.site i = Nineteen.place j.s src m) →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ t ∈ Set.Icc lo hi,
      ageAt j (r.site i) t < j.s.growing) →
    (j.n = 0 ∨ ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi) →
    Price a j r f lo hi ∧ RouteOpen a j r f lo hi z

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
