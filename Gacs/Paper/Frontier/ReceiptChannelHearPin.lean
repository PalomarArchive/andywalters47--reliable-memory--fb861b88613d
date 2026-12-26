module

public import Gacs.Paper.Frontier.ReceiptChannelOrigin

/-! §§18–19.4. VERIFIER #4309. Positive one-arm latch target for Frontier.commonLatch; no switch is assumed to receive, refresh, stop or decode correctly. -/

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
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) (r : Line) (o : ℤ) (i : ℕ)

/-- Only sender commitments are requested. The forward locations need no
particular utility bit and the receiver may carry a stale hearing. -/
def Launch (f : Live.Field) (h : ℤ) (base endAt : Time) (w : Time) (p : Token) :=
  p.home = h ∧ Novel a j r f w p ∧ base+j.s.high ≤ w ∧ stop j r w ≤ endAt

/-- Old observations and clocks on a recent service interval. Two distinct
age reports are necessary for renewal from an arbitrary stale age. -/
structure Service (lo base endAt : Time) (n : ℕ) (h : ℤ) (ink : Ribbon.Ink) : Prop where
  separated : r.touches = false
  destination : r.site (r.q j.s+h) = point j o i
  warm : EarlyStrip.margin j lo ≤ base
  armed : 1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j o i base
  recent : heightAt j o i endAt < heightAt j o i base + Live.quiet j.s
  lanes : ∀ f : Live.Field, f = .age ∨ f = .doomed ∨ f = .util →
    Route a j r f base endAt ∧ (∀ t ∈ Set.Icc base endAt, Valid a j r f t) ∧
      Ordered a j r f base endAt
  wire : Connected a j r base endAt
  ages : ∃ w p y b, Launch a j r .age h base endAt w p ∧ Launch a j r .age h base endAt y b ∧
    stop j r w ≤ y ∧ p.time ≠ b.time
  flag : ∃ w p, Launch a j r .doomed h base endAt w p
  data : ∃ w p, Launch a j r .util h base endAt w p
  safe : heightAt j o i endAt = n → ∀ s ∈ Set.Icc base endAt,
    Live.safe j.s (some (ageAt j (r.site h) s)) = true
  alive : ∀ s ∈ Set.Icc base endAt, Ballot.bit j (r.site h) s = false
  fixed : ∀ bit, Post.uses j.s i bit → ∀ s ∈ Set.Icc base endAt,
    (Caller.bank a.frame j.n (j.h (r.site h) s)).narrow (Slot.box Slot.util bit) =
      ink i (Slot.box Slot.util bit)

/-- Service is needed for the test age and for potential actual stops only.
The endpoint is the old state used in that local call, not an assumed end
of the program. The interval and arm may vary from call to call. -/
def Offers (lo hi cut : Time) (n : ℕ) (d : Bool) (ink : Ribbon.Ink) :=
  ∀ ⦃v u t⦄, Post.Read j o lo hi i v u t → t ≤ cut →
    (Post.memory j o i v).latch.receiving = true →
    (heightAt j o i v = n ∨
      Live.stop j.s .guarded (heightAt j o i v) (Post.memory j o i v).latch = true) →
    ∃ r base h, (!r.k) = d ∧ Service a j r o i lo base v n h ink

section
variable (goal : Goal) (s : Stage (Assembly.receiver.design goal) goal.val) (e : s.Task)

def Far (hi cut : Time) (n : ℕ) (d : Bool) (w : s.U.S) :=
  let x := Ribbon.receiver305 goal
  ∃ ink,
    (∀ i, Preserve.watched s i →
      Offers x s e.x i (seedAt s.s e.u) hi cut n d ink) ∧
    Preserve.Exact (s:=s.s) x.scale ink ∧ Ribbon.readBand (x.headerWidth s.n) Slot.util ink = w ∧
    (seenLetter s.U.L w →
      ∀ p, (Post.memory s e.x (controlPitch s p) (seedAt s.s e.u)).latch.receiving = true)

/-- An unobserved silent letter has no matching adjacency requirement. -/
def Side (hi cut : Time) (n : ℕ) (d adj : Bool) (w : s.U.S) :=
  (adj = false ∧ Far goal s e hi cut n d w) ∨
  (adj = true ∧ Spool.Sent goal s e hi cut n d w)

end

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
