module

public import Gacs.Paper.Frontier.ReceiptCoilPrimePrice
public import Gacs.Paper.Uniform.LiveSeal
public import Gacs.Paper.Uniform.LiveFenceGate

/-! VERIFIER #4309. Target of the isolated guarded age writeback trial. -/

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

/-- A physical old-read permit, restricted to a genuine outgoing member.
The date at the right end constrains the actual committed switch. -/
def Rent {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi : Time) : Prop :=
  ∀ i, r.inside j.s i → ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead j.A (r.site i) u t →
    let c := sight a j (r.site i) u
    needsAge f (r.land j.s i) c.center.here = true →
    ∀ z, Live.sent j.s .guarded c r.k (r.land j.s i) f = some z → ageBound j.s c.center.here z

/-- Exact scope of the geometry adapter. When the guard is staged, Route
adds Permit to its former geometry. Restricting that geometry then adjoining
a certificate gives the premise for each prefix by construction. -/
def CleanSeal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field)
    {src : ℤ} {sp : ℕ} {s₀ lo hi : Time},
    j.BodyStrip src s₀ hi sp → EarlyStrip.margin j s₀ ≤ lo →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∃ m < j.s.Q, r.site i = Nineteen.place j.s src m) →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ t ∈ Set.Icc lo hi,
      ageAt j (r.site i) t < j.s.growing) →
    (j.n = 0 ∨ ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi) →
    (f = .util → Channel.Connected a j r lo hi) →
    Initially a j r f lo hi →
    (∀ b ≤ hi, Permit a j r f lo b → Channel.Route a j r f lo b) →
    Permit a j r f lo hi ∧ Rent a j r f lo hi

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
