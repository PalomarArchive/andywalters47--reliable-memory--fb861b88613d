module

public import Gacs.Paper.Frontier.ReceiptChannelHear

/-! §§19.4 and 20.7. VERIFIER #4309. Positive age-lease pin for Frontier.commonLatch over the gap between stable payload periods. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
def outside (s : Level) (n : ℕ) : Prop :=
  n ≤ Live.margin s ∨ s.process < n + Live.margin s

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) (r : Line) (o : ℤ) (i : ℕ)

/-- The trailing link can vary or disappear after the last proved
carrier time. Require only a physical age restriction on subsequent
old observations that actually address this position. The suffix is
empty if service persists right through the tested read. -/
def Tail (lo hi finish endAt : Time) (d : Bool) :=
  ∀ ⦃y v b⦄, Post.Read j o lo hi i y v b → finish < b → b ≤ endAt →
    ∀ z ref, Live.addressed j.s .guarded (sight a j (point j o i) v) (!d) .age =
      some (z,ref) → outside j.s z.posted ∧ z.posted < j.s.U

/-- A recent pair of launches on the age lane suffices. The old
donor may cross Finish, change the utility tape, or reset to age zero.
The observation dates charged here start at the receiver's warm cut. -/
structure Guard (lo hi base finish endAt : Time) (h : ℤ) : Prop where
  destination : r.site (r.q j.s+h) = point j o i
  start : EarlyStrip.margin j lo ≤ base
  armed : 1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j o i base
  last : finish ≤ endAt
  price : endAt ≤ base + ((20*Live.margin j.s:ℕ):Time)*j.s.high
  path : Route a j r .age base finish
  valid : ∀ t ∈ Set.Icc base finish, Valid a j r .age t
  order : Ordered a j r .age base finish
  ages : ∃ w p y b, Launch a j r .age h base finish w p ∧ Launch a j r .age h base finish y b ∧
    stop j r w ≤ y ∧ p.time ≠ b.time
  dark : ∀ v ∈ Set.Icc base finish, outside j.s (ageAt j (r.site h) v)
  tail : Tail a j o i lo hi finish endAt (!r.k)

/-- For every earlier eligible call, either supply the stable packet
service or justify a protected changeover through either age lane.
At the chosen test age both sides still have to justify admissibility. -/
def Windows (lo hi cut : Time) (n : ℕ) (d : Bool) (ink : Ribbon.Ink) :=
  ∀ ⦃v u t⦄, Post.Read j o lo hi i v u t → t ≤ cut →
    (Post.memory j o i v).latch.receiving = true → Live.margin j.s ≤ heightAt j o i v →
    (∃ r base h, (!r.k) = d ∧ Service a j r o i lo base v n h ink) ∨
    (heightAt j o i v ≠ n ∧ ∃ r base finish h, Guard a j r o i lo hi base finish v h)

/-- Direct consumer Channel.heard → Frontier.commonLatch. Two live
local inputs beyond the receiver's Stretch, pitch and Agenda. Width of
the clock allowance comes from Agenda. Windows is a case split with two
cases: stable extended Service (the earlier one-arm inputs) or Guard
(dated physical route, two actual age launches, sender ages outside
the safe interval, and any later addressed ages outside it). The
second conclusion supplies Offers without assuming a stopping call or
future latch success. The field still needs both Side histories,
initial listening, exact decoded bands and a common permitted date.
The two age windows do not establish spatial epoch coherence. -/
def BandTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {pivot i n : ℕ} {lo hi cut : Time},
    Stretch j o lo hi pivot → i < j.s.Q → Agenda j o lo hi n cut →
    (∀ {r base finish v h},
      Guard a j r o i lo hi base finish v h →
      v ≤ hi → heightAt j o i v < j.s.compute →
      (Post.memory j o i v).latch.receiving = true →
      ((Post.memory j o i v).latch.port (!r.k)).age.isSome = true ∧
      heightAt j o i v < ((Post.memory j o i v).latch.port (!r.k)).atAge + Live.quiet j.s ∧
      Live.safe j.s ((Post.memory j o i v).latch.port (!r.k)).age = false ∧
      Live.stop j.s .guarded (heightAt j o i v) (Post.memory j o i v).latch = false) ∧
    (∀ {d ink}, Windows a j o i lo hi cut n d ink → Offers a j o i lo hi cut n d ink)

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
