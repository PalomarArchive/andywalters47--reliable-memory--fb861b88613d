module

public import Gacs.Paper.Frontier.ReceiptReverseCost
public import Gacs.Paper.Frontier.MarchRise

/-! §§16.4,18.1. Read both charged strict increases from FRESH's actual body-strip clock trace. Either direction uses the same physical age. The final age bound is on senders, not the receiving colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

def indices (j : Stage a.design δ) (o : ℤ) (k : Bool) (n : ℕ) : ℤ :=
  Nineteen.place j.s o (Live.Mail.place j.s k n).toNat

theorem pitchIndex (on : n < j.s.Q) (k : Bool) :
    (Live.Mail.place j.s k n).toNat < j.s.Q := by
  have := (Live.Mail.onto j.s k (i:=n) ⟨by omega,by omega⟩).2
  omega

theorem paidDays (s : Level) (t : Time) :
    t ≤ firstRise s t ∧ firstRise s t ≤ issueCut s t ∧ issueCut s t ≤ secondRise s t ∧
    secondRise s t ≤ offerBy s t := by
  refine ⟨le_self_add,le_self_add.trans (le_self_add.trans le_self_add),le_self_add,?_⟩
  unfold offerBy mailBy sweepBy fillTime renewedBy
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

variable {o : ℤ} {pivot : ℕ} {b e base : Time}
    (strip : j.BodyStrip o b e pivot) (late : EarlyStrip.margin j b ≤ lo)
    (through : hi ≤ e)
include strip late through

theorem rises (on : n < j.s.Q) (atStart : lo ≤ w) (room : firstRise j.s w ≤ hi)
    (young : ageAt j (indices a j o k n) hi ≤ j.s.process) :
    ageAt j (indices a j o k n) w < ageAt j (indices a j o k n) (firstRise j.s w) := by
  have on' := pitchIndex a j on k
  have a₀ := late.trans atStart
  have price := strip.fund.fit
  have endAt := (strip.monotone on' a₀ ((paidDays j.s w).1.trans room) through).trans young
  have cap : j.s.process ≤ Gap15.stopAt j.s :=
    le_self_add.trans (price.1.trans ((le_self_add : Gap15.growAt j.s ≤
      Gap15.growAt j.s + Gap15.expandAges*j.s.Q).trans price.2.1.ge))
  exact strip.relativeRise on' a₀ (endAt.trans cap) le_rfl (room.trans through)

theorem advances (earlier : lo ≤ base) (room : offerBy j.s base ≤ hi)
    (young : ∀ n, n < j.s.Q → ageAt j (indices a j o k n) hi ≤ j.s.process) :
    Advances a j (indices a j o k) lo base hi := by
  obtain ⟨first,mid,step,last⟩ := paidDays j.s base
  have endAt := last.trans room
  have size := (stages j.s).1
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro n on t span
    have ok := strip.monotone (pitchIndex a j on k) (late.trans span.1) span.2 through
    have high : j.s.process < j.s.growing := (stages j.s).2.2.2.1
    exact (ok.trans (young n on)).trans_lt high
  · intro n on t u l r h
    exact strip.monotone (pitchIndex a j on k) (late.trans l) r (h.trans through)
  · exact fun n on => rises a j strip late through on earlier
      (mid.trans (step.trans endAt)) (young n on)
  · exact rises a j strip late through (by omega) (earlier.trans (first.trans mid))
      endAt (young _ (by omega))
  have on : j.s.Q-1 < j.s.Q := by omega
  have atEnd := pitchIndex a j on k
  refine ⟨o,b,e,pivot,_,strip,atEnd,rfl,late,through,?_⟩
  intro t span
  have price := strip.fund.fit
  have cap : j.s.process ≤ Gap15.stopAt j.s :=
    le_self_add.trans (price.1.trans ((le_self_add : Gap15.growAt j.s ≤
      Gap15.growAt j.s + Gap15.expandAges*j.s.Q).trans price.2.1.ge))
  exact (strip.monotone atEnd (late.trans span.1) span.2 through).trans ((young _ on).trans cap)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


