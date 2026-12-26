module

public import Gacs.Paper.Frontier.ReceiptGatedView
public import Gacs.Paper.Frontier.ReceiptChannelTrigger
public import Gacs.Paper.Frontier.FloorDateUse
public import Gacs.Paper.Frontier.ReceiptSafeStripe
public import Gacs.Paper.Frontier.FloorGoal

/-! §§18–20.7. An actual joint trigger has no global simultaneity
guarantee. Demand temporal support from both decoded sources.
The common pitch may be supplied directly or by strict overlap
on any set of physically observed pitches. The older sender
packet may precede the entry date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

def payAt (t : Time) := min t (e.u+j.s.next.low/16)

/-- The actual source bank either decodes an occupied donor stamped
at a later time and already captured by the price date, or is blank
while no visible donor can be seen. No agreement of the raw neighbour
inputs is part of this test. -/
def backed (d : Bool) (ink : Ribbon.Ink) (adj : Bool) (t : Time) : Prop :=
  let word := Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink
  (∃ y q v, Ten.nearSide j.s.next.B e.x d y ∧ q ∈ Set.Ioo e.u e.v ∧
    payAt g j e t ≤ q ∧ Nineteen.last j.r j.h y v q ∧
    j.U.L.present (retained j.r j.h y v) ∧ j.paints (retained j.r j.h y v) word ∧
    adj = decide (y = Ten.shift e.x d j.s.next.B ∧
      j.U.L.fits (decoded j.r j.h e.x q) (retained j.r j.h y v)) ∧
    ∀ c, currentWord j.r j.h y c v → c ≤ payAt g j e t) ∨
  (¬seenLetter j.U.L word ∧ ∀ y, Ten.nearSide j.s.next.B e.x d y →
    ¬seenLetter j.U.L (decoded j.r j.h y (payAt g j e t)))

def bothAt (p : Channel.MapAt) (s : ℕ → Time) (d : Bool) (i : ℕ) :=
  Preserve.watched j i ∧ e.u < s i ∧
    backed g j e d (p.roll s d) (p.pin (Ribbon.receiver305 g) j s d) (s i)

def overlap (p : Channel.MapAt) (s : ℕ → Time) :=
  ∃ tests : Finset ℕ,
    tests.card < (tests.filter (bothAt g j e p s false)).card +
      (tests.filter (bothAt g j e p s true)).card

/-- One paid stretch and the sender tests for that stretch only.
A late opinion on either side cannot simply be paired with an
older contradictory one on the other side. -/
def support : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) →
    let a := Ribbon.receiver305 g
    let lo := seedAt j.s e.u
    ∃ hi cut n p, Stretch j e.x lo hi (j.s.Q/2) ∧ e.u ∈ Set.Icc lo hi ∧
      lo+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ e.v ∧
      Agenda j e.x lo hi n cut ∧
      (∀ i, Preserve.watched j i → (Post.memory j e.x i lo).latch.receiving = true) ∧
      Channel.Supply a j e.x lo hi cut n p ∧
      ∀ read, Channel.Switched a j e.x lo hi cut read → overlap g j e p read

def CrossGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    (j.startBirth → support g j → Window g j) ∧
    (j.n = 0 → support g j → Progress j ∧
      ∀ e : j.Task, e.clearWork → ∃ out, Run Assembly.receiver g e out)
end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
