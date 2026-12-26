module

public import Gacs.Paper.Frontier.ReceiptCoilService

/-! VERIFIER #4309, supplier for §18.4 to §19.4, both directions, including an occupied extension. -/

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

/-- Guaranteed opportunity from any specified date inside an active
interval, in units of the upper dwell and the full extended distance. -/
def offerBy (q : ℤ) (w h : Time) := w+300*(q.toNat:Time)*h

/-- Exact origin rather than a free copy. The code obtained at an occupied
switch is the actual post from that pitch on that earlier read. -/
def Issues {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (i : ℤ) (u v : Time) (p : Token) :=
  p.home=i ∧ switch j.h (r.site i) v ∧ PhysicalRead j.A (r.site i) u v ∧
    Channel.row a j r f u i = none ∧ Channel.row a j r f v i = some p ∧
    p.time = ageAt j (r.site i) u ∧
    r.ink j.s p = Live.issued (sight a j (r.site i) u).center.here f

/-- §18.4 → Coil.transported and the latch renewal for Frontier.commonLatch.
Seven inputs. Route, compatible Entry, leading age guard Price, sender
pre-growth, Quick at actual sender coordinates, one initially clear
leading position after two dwells, and 300(Q+L)H calendar room. The dwell
ratio comes from the actual level. No assumption of a later clear opening,
any launch, acceptance, or service at a downstream date.
For use at the latch, stamping after a real age rise and eliminating
older duplicates, holding source bits through receipt, matching both
sides at one date and the silent or changeover cases remain. -/
def PostingTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi w : Time),
    Channel.Route a j r f lo hi → Entry a j r f lo hi → Price a j r f lo hi →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ u ∈ Set.Icc lo hi,
      ageAt j (r.site i) u < j.s.growing) →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi) →
    (∃ z, lo+2*j.s.high ≤ z ∧ z ≤ w ∧ Channel.row a j r f z (r.q j.s-1) = none) →
    offerBy (r.q j.s) w j.s.high ≤ hi →
    ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s →
      ∃ u v p, w < u ∧ v ≤ offerBy (r.q j.s) w j.s.high ∧ Issues a j r f i u v p


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
