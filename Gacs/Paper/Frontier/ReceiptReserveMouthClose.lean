module

public import Gacs.Paper.Frontier.ReceiptReserveMouthBand

/-! §19.4. The latch must close by the first paid overlap, whichever side dictated the preceding waits. The two sender ages and the two original sampling dates may differ. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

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

def admissible (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (n : ℕ)
    (cut : Time) (d : Bool) :=
  ∀ ⦃w t⦄, Post.Read j o lo hi i w w t → heightAt j o i w = n → t ≤ cut →
    (Post.memory j o i w).latch.receiving = true →
      Post.stableAt j.s n ((Post.memory j o i w).latch.port d)


section
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut)
  (path : Span a j o lo k n start finish head beginAt anchor cut ink)
include b on cal path

end

variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut)
  (path : Span a j o lo k n start finish head beginAt anchor cut ink)
include b on cal path

end Mouth
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
