module

public import Gacs.Paper.Frontier.ReceiptCoilCold
public import Gacs.Paper.Gap15.ClockFinishSpan

/-! VERIFIER #4309. Last active posting interval and a physical silence deadline at the §19.4 receiver. -/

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
/-- §§16.4,18,19.4 → Frontier.commonLatch. Start from a donor mark
with at least 450 Q ages remaining before the posting gate. Select
the actual later pitch crossing when every donor can still post.
Pay for its last full service, the rest of this strip, the whole
split interval and up to 700 billion Q upper dwells after it. A
continuing physical channel cannot pass the guard from that crossing
to this deadline. Neither an arrival nor a silence premise is needed.

Eleven local inputs beyond the ordinary receiver agenda. Warm full
donor strip, FinishSpan, donor alignment, dated old opening, tested
physical route, entry markers, active sender permit, active acknowledgment price, Quick
above zero, K≥2^37, and continued thaw on this pitch only after splitEnd.
The last premise vanishes if testing within the Finish span. No
claim that a disappearing extension persists through the split.
The field still needs those physical histories or their broken-path
alternative, both eligible periods and the common observation date. -/
def AcrossTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (lo z high : Time),
    2^37 ≤ j.s.plan.K →
    ∀ {src h : ℤ} {s₀ atCut : Time} {sn sp : ℕ},
    (r.L:ℤ) ≤ h → h < r.q j.s →
    j.BodyStrip src s₀ high sp → EarlyStrip.margin j s₀ ≤ lo →
    j.FinishSpan src atCut high sp →
    sn < j.s.Q → r.site h = Nineteen.place j.s src sn →
    (∀ i, (r.L:ℤ) ≤ i → i < r.q j.s →
      ∃ m < j.s.Q, r.site i = Nineteen.place j.s src m) →
    lo+2*j.s.high ≤ z → z ≤ high →
    ageAt j (r.site h) z + 450*j.s.Q ≤ j.s.growing →
    Channel.row a j r .age z (r.q j.s-1)=none →
    ∃ start hi, z ≤ start ∧ hi = reportsBy j.s start ∧ hi ≤ high ∧
      ageAt j (r.site h) hi + j.s.Q = j.s.growing ∧
      high ≤ hi+20000*(j.s.Q:Time)*j.s.high ∧
      ∀ {dst : ℤ} {d₀ d₁ endAt : Time} {dn dp : ℕ},
      hi ≤ endAt →
      endAt ≤ splitEnd j.s high+700000000000*(j.s.Q:Time)*j.s.high →
      Channel.Survey a j r .age lo endAt → Channel.Permit a j r .age lo hi →
      Entry a j r .age lo hi → Price a j r .age lo hi →
      (j.n = 0 ∨ ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi) →
      (∀ v ∈ Set.Ioc (splitEnd j.s high) endAt, (j.A.F (j.h (r.site h) v)).frozen.val = 0) →
      Stretch j dst d₀ d₁ dp → dn < j.s.Q → r.site (r.q j.s+h) = point j dst dn →
      EarlyStrip.margin j d₀ ≤ start → endAt ≤ d₁ → heightAt j dst dn endAt < j.s.compute →
      let heard := (Post.memory j dst dn endAt).latch
      let age := heightAt j dst dn endAt
      heard.receiving = true →
        age < (heard.port (!r.k)).atAge + Live.quiet j.s ∧
        Live.stop j.s .guarded age heard = false

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
