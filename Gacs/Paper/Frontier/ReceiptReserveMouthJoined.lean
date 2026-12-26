module

public import Gacs.Paper.Frontier.ReceiptReserveMouthQuiet
public import Gacs.Paper.Frontier.ReceiptCommon

/-! §§18–20.7. One age trial may use sending or silent service on either side. On the sending side the common-date test refers to the donor, not to any state of the receiving apparatus. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
open Loading
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

open Loading.Post Caller.Field ClearLine
namespace Mouth
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {k : Bool} {lo hi start finish beginAt anchor cut base stop : Time} {head n : ℕ}
  {ink : Ribbon.Ink}
local notation "Donor" => Post.body j o (!k)


open Stage.Pending
variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)
    (e : j.Task) {hi cut t : Time} {n : ℕ}



def Arrivals (hi cut t : Time) (n : ℕ) (d : Bool) :=
  let x := momentInput goal j e t
  (∃ start finish head beginAt anchor ink,
    Span (Ribbon.receiver305 goal) j e.x (seedAt j.s e.u) (!d) n start finish head beginAt anchor cut ink ∧
    j.paints (x.side d) (Ribbon.readBand ((Ribbon.receiver305 goal).headerWidth j.n) Slot.util ink) ∧ x.adjacent d = true) ∨
  (Quiet j e.x (seedAt j.s e.u) hi cut d ∧ ¬seenLetter j.U.L (x.side d))

variable (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2))
  (cal : Calendar j e.x (seedAt j.s e.u) hi n cut)
  (arrival : ∀ d, Arrivals goal j e hi cut t n d)
include b cal arrival

end Mouth
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
