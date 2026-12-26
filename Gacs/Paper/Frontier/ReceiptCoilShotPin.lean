module

public import Gacs.Paper.Frontier.ReceiptCoilFeeExtend

/-! VERIFIER #4309. The actual single-trigger interface, on either oriented extended route and at any interior test pitch. -/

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
/-- Sections 18 and 19.4. On either kind of tested route the three lanes
may have different openings. Use just the prefix price through each.
For a touching seam the arrival tag is true. -/
structure Supply {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (src dst h : ℤ)
    (sp sn dn : ℕ) (s₀ lo start hi : Time) : Prop where
  strip : j.BodyStrip src s₀ hi sp
  thaw : EarlyStrip.margin j s₀ ≤ lo
  address : (r.L:ℤ) ≤ h ∧ h < r.q j.s ∧ sn < j.s.Q ∧
    r.site h = Nineteen.place j.s src sn ∧ r.site (r.q j.s+h) = point j dst dn
  align : ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s →
    ∃ m < j.s.Q, r.site i = Nineteen.place j.s src m
  active : ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ t ∈ Set.Icc lo hi,
    ageAt j (r.site i) t < j.s.growing
  swift : j.n = 0 ∨ ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi
  wire : Channel.Connected a j r lo hi
  tested : ∀ f, f = Live.Field.age ∨ f = .doomed ∨ f = .util →
    Channel.Route a j r f lo hi ∧ Entry a j r f lo hi ∧
    ∃ z, lo+2*j.s.high ≤ z ∧ z ≤ start ∧
      Channel.row a j r f z (r.q j.s-1)=none ∧ Price a j r f lo z
  paid : reportsBy j.s start ≤ hi ∧ hi ≤ start+spanCost j.s

/-- Frontier.commonLatch via the single physical closing read of §19.4.
At any listening end of a recent service interval, return actual source dates
for the old age, doom and both utility bits. At a closing read the final mask
uses exactly doom, preserving the two bits from one donor call or erasing
both. No assumption of a canonical word, retirement, safe age, matching
program output or agreement of source dates. No simultaneous epoch assertion.

Ten local inputs beside the receiver Stretch, pitch, funded K, warm date
and the old call of interest. Warm donor strip, endpoint positions, donor
alignment, active posting ages, Quick above floor, unmasked Connected link,
tests, coherent entries, paid openings and elapsed interval. For the Frontier
field one still needs the existence of these intervals, earlier gate or
absence cases, packet retention across pitches and a compatible date on the
two sides. The intervening arm is part of the tested geometry. -/
def ShotTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line)
    {src dst h : ℤ} {sp sn dn dp : ℕ} {s₀ lo start hi d₀ d₁ : Time},
    Supply a j r src dst h sp sn dn s₀ lo start hi →
    1024 ≤ j.s.plan.K → Stretch j dst d₀ d₁ dp → dn < j.s.Q →
    EarlyStrip.margin j d₀ ≤ start → hi ≤ d₁ → heightAt j dst dn hi < j.s.compute →
    Live.margin j.s ≤ heightAt j dst dn hi →
    let z := (Post.memory j dst dn hi).latch
    let side := !r.k
    z.receiving = true →
    ∃ x ∈ Set.Icc start hi, ∃ y ∈ Set.Icc start hi, ∃ m ∈ Set.Icc start hi,
      (z.port side).age = some (ageAt j (r.site h) x) ∧
      heightAt j dst dn hi < (z.port side).atAge + Live.quiet j.s ∧
      (z.port side).adj = r.touches ∧ (z.port side).doomed = Ballot.bit j (r.site h) y ∧
      (∀ b, Post.digit j dst dn hi side b =
        (Caller.bank a.frame j.n (j.h (r.site h) m)).narrow (Slot.box Slot.util b)) ∧
      ∀ {u t cut}, Post.closingRead j dst d₀ d₁ dn hi u t →
        Post.Gate j dst d₀ d₁ dn cut → t ≤ cut →
        Live.safe j.s (some (ageAt j (r.site h) x)) = true ∧
        ((Post.memory j dst dn cut).latch.port side).adj = r.touches ∧
        ∀ b, Post.digit j dst dn cut side b =
          ((!Ballot.bit j (r.site h) y) &&
            (Caller.bank a.frame j.n (j.h (r.site h) m)).narrow (Slot.box Slot.util b))

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
