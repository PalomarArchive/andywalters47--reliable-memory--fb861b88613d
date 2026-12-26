module

public import Gacs.Paper.Frontier.ReceiptCoilPass

/-! VERIFIER #4309. A protected handover from actual old carrier reads to the next §19.4 guard test. -/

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
/-- §§18–19.4 → Frontier.commonLatch. A real pre-Finish service
and the continuing geometry, including silent times and a possible
member reset. Carry active observations through the transition without
an assumption about any later message, age, acknowledgment, posting
or stopping behavior. The receiver cannot latch at its next test when
the actual donor was already beyond eligibility before the active window.
Local inputs beyond caller-supplied receiver agenda and orientation:
the six age RouteOpen conditions, a paid interval for reports, a
warm donor BodyStrip, alignment, the 20-margin lease, the continuing
physical route with thawed donor, the old donor past the eligible age.
The route need not stay active after hi. Physical service histories,
broken-channel handling, frozen data and tags on the complementary
branch and the joint observation date are still needed by the field. -/
def ColdTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (lo hi start endAt : Time),
    RouteOpen a j r .age lo hi start → reportsBy j.s start ≤ hi → hi ≤ endAt →
    endAt ≤ start+((20*Live.margin j.s:ℕ):Time)*j.s.high →
    1024 ≤ j.s.plan.K →
    ∀ {src dst h : ℤ} {s₀ d₀ d₁ : Time} {sn dn sp dp : ℕ},
    (r.L:ℤ) ≤ h → h < r.q j.s →
    j.BodyStrip src s₀ hi sp → EarlyStrip.margin j s₀ ≤ lo →
    sn < j.s.Q → r.site h = Nineteen.place j.s src sn →
    Stretch j dst d₀ d₁ dp → dn < j.s.Q → r.site (r.q j.s+h) = point j dst dn →
    EarlyStrip.margin j d₀ ≤ start → endAt ≤ d₁ → heightAt j dst dn endAt < j.s.compute →
    Channel.Survey a j r .age lo endAt →
    (∀ v ∈ Set.Icc hi endAt, (j.A.F (j.h (r.site h) v)).frozen.val = 0) →
    j.s.process < ageAt j (r.site h) start + Live.margin j.s →
    Channel.Tail a j dst dn d₀ d₁ hi endAt (!r.k) ∧
    let heard := (Post.memory j dst dn endAt).latch
    let age := heightAt j dst dn endAt
    heard.receiving = true →
    age < (heard.port (!r.k)).atAge + Live.quiet j.s ∧
      Live.stop j.s .guarded age heard = false

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
