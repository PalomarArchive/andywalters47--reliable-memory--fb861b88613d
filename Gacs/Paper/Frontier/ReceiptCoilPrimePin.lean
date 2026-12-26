module

public import Gacs.Paper.Frontier.ReceiptCoilShot

/-! VERIFIER #4309. Active lane suppliers at a single physical floor snapshot. -/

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
/-- At floor zero an initial row is just one physical snapshot. The
receiver and relay need not be empty. There is no subsequent price or
opening in this predicate. Above floor, retain compatibility across
the one initial dwell pending a proof with staggered incoming writes. -/
def Initially {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi : Time) :=
  Channel.row a j r f lo (r.q j.s-1) = none ∧
    ((j.n = 0 ∧ ∃ n : ℕ, lo = n ∧ Channel.Valid a j r f lo ∧
      ∃ marks, rowOK r.L (r.q j.s) marks ∧
        ∀ i, inside r.L (r.q j.s) i →
          Channel.row a j r f lo i = Spool.cell (marks i)) ∨
      Entry a j r f lo hi)

def launchCost (s : Level) := 130*(s.Q:Time)*s.high

/-- Frontier.commonLatch → Coil.shot. Supply every active lane from the
true entry row, even if the head first posts before two dwells have
elapsed. No hypothesis of an opening, expiration or a paid test beyond
the entry. The supporting dates are shared across fields.
Nine inputs from ShotTarget remain, replacing the coherent entries and
paid openings by Initially and including the elapsed launch reserve in
the window price. On the floor Quick follows from the ordinary grid.

Upstream still needs only the original tested geometry and posting band, the right
entry (or quiet release from a bad start), a listening phase or absence
at each watched pitch, and compatibility at one observation date. This
does not assume a common capture date or conclusion of a later call. -/
def PrimeTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line)
    {src dst h : ℤ} {sp sn dn : ℕ} {s₀ lo start hi : Time},
    j.BodyStrip src s₀ hi sp → EarlyStrip.margin j s₀ ≤ lo →
    ((r.L:ℤ) ≤ h ∧ h < r.q j.s ∧ sn < j.s.Q ∧
      r.site h = Nineteen.place j.s src sn ∧ r.site (r.q j.s+h) = point j dst dn) →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∃ m < j.s.Q, r.site i = Nineteen.place j.s src m) →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ t ∈ Set.Icc lo hi,
      ageAt j (r.site i) t < j.s.growing) →
    (j.n = 0 ∨ ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi) →
    Channel.Connected a j r lo hi →
    (∀ f, f = Live.Field.age ∨ f = .doomed ∨ f = .util →
      Channel.Survey a j r f lo hi ∧ Initially a j r f lo hi) →
    lo+launchCost j.s ≤ start → reportsBy j.s start ≤ hi → hi ≤ start+spanCost j.s →
    Supply a j r src dst h sp sn dn s₀ lo start hi

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
