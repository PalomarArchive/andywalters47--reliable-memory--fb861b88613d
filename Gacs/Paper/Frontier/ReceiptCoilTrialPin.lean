module

public import Gacs.Paper.Frontier.ReceiptCoilPrime

/-! VERIFIER #4309. Pick a physical test locally inside the deadline rather than requiring the final age to be safe. -/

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
/-- §19.4. Count physical observations at the selected receiving pitch.
Charge only an offer of an unsafe numerical age that differs from the
stored age. A repeated number cannot renew atAge. Both sides of the
same pitch can be covered by the same interval. Endpoint data uses
the old observed state, never a later stop. -/
def Risk {D : Design} {ε : ℝ} (j : Stage D ε) (o : ℤ) (lo hi cut : Time)
    (i base n : ℕ) (u : Time) :=
  ∃ w t d, Post.Read j o lo hi i w u t ∧ t ≤ cut ∧ heightAt j o i u ≤ n ∧
    base < heightAt j o i u + Live.quiet j.s ∧
    Post.fresh j.s (Post.port j o i u) d ∧
    Live.safe j.s (Post.offer j.s (Post.port j o i u) d).age ≠ true

/-- N upper dwells on the thawed receiver cost at most this many
candidate stopping ages, including the entire unexpired tail. -/
def blockCost (s : Level) (N : ℕ) := (3*N+266)/264 + Live.quiet s

def paidRisks {D : Design} {ε : ℝ} (j : Stage D ε) (o : ℤ) (lo hi cut : Time)
    (i base n : ℕ) : Prop :=
  ∃ (count : ℕ) (beginAt : Fin count → Time) (length : Fin count → ℕ),
    base + (∑ k, blockCost j.s (length k)) ≤ n ∧
    ∀ u, Risk j o lo hi cut i base n u →
      ∃ k, u ∈ Set.Icc (beginAt k) (beginAt k + (length k:Time)*j.s.high)

/-- Frontier.commonLatch via the Gate half of Floor.Actual. Choose a
paid test locally anywhere up to the nominated late deadline. No
simultaneous safe deadline on all receiver cells required. Arbitrary
initially shut latches and safe or already expiring live readings are
admitted. The windows need only cover active threats to an age trial.

Three remaining local inputs on the caller's Stretch, Agenda and pitch.
An initial age base at least the margin with a safe or expiring hearing
at that base, physical interval coverage of the two directions' unsafe
changes, and their combined numerical budget. To use this on all clear
tasks we need that initial bound and actual charged episodes (including
any stutters, damaged guard overhang, first activation and delivery
gaps). The common-date test after closure is separate. -/
def TrialTarget : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi cut : Time} {pivot i base n : ℕ} {scope : Bool},
    ReceiverSpan j o lo hi pivot scope → Reserve.Mouth.Agenda j o lo hi n cut →
    i < j.s.Q → Live.margin j.s ≤ base →
    Post.legalAt j.s base (Post.memory j o i lo).latch →
    paidRisks j o lo hi cut i base n →
    Post.Gate j o lo hi i cut

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
