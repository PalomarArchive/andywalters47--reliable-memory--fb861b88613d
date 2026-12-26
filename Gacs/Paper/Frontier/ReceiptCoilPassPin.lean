module

public import Gacs.Paper.Frontier.ReceiptCoilRecent

/-! VERIFIER #4309. §19.4 positive receipt at an actual stop. Handle a later silent or cold changeover without treating silence as an immediate vacancy. -/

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
/-- Age of the frozen side at a stopping call and the temporal restriction
it imposes on the donor. Before a 20-margin physical timeout, any later
addressed stamp on the supplied Tail must be cold or absent. Thus even
after a sender reset the actual stopping age must still come from a warm
part of the older epoch. On the shortest service window the donor itself
is no more than 440 Q above the last permitted age at the end.
For the Frontier.commonLatch use, a legal donor is still needed on
the active window, chronological cold coverage through any silent
remainder, correct data and tags, and one common observation date.
Local inputs are RecentTarget's ten plus the 20-margin calendar
bound and Tail. The latter is empty when endAt = hi. K≥1024 and the
receiver conditions are supplied by a receiver agenda and Stretch. -/
def PassTarget : Prop :=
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
    (1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j dst dn start) →
    Channel.Tail a j dst dn d₀ d₁ hi endAt (!r.k) →
    let heard := (Post.memory j dst dn endAt).latch
    let age := heightAt j dst dn endAt
    heard.receiving = true →
    age < (heard.port (!r.k)).atAge + Live.quiet j.s ∧
    (Live.stop j.s .guarded age heard = true →
      (∃ m ∈ Set.Icc start hi, ((Post.frozen j.s age heard).port (!r.k)).age =
        some (ageAt j (r.site h) m) ∧
        Live.safe j.s (some (ageAt j (r.site h) m)) = true) ∧
      Live.margin j.s < ageAt j (r.site h) hi ∧
      ageAt j (r.site h) start + Live.margin j.s ≤ j.s.process ∧
      (hi = reportsBy j.s start →
        ageAt j (r.site h) hi + Live.margin j.s ≤ j.s.process + 440*j.s.Q))

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
