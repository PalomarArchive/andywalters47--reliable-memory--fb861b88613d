module

public import Gacs.Paper.Frontier.ReceiptReserveMouthRead

/-! §19.4. An uncovered port needs only expired age traffic up to this cut. Fresh scratch, paired messages and an initial zero payload are unnecessary because closing clears that side. -/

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

def Quiet (j : Stage D δ) (o : ℤ) (lo hi cut : Time) (d : Bool) :=
  ∀ i < j.s.Q,
    ((Post.memory j o i lo).latch.port d).atAge + Live.quiet j.s ≤ Live.margin j.s ∧
    ∀ ⦃w u t⦄, Post.Read j o lo hi i w u t → t ≤ cut →
      (Post.offer j.s (Post.port j o i u) d).age.isSome = true →
        heightAt j o i u + Live.quiet j.s ≤ Live.margin j.s

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (cal : Calendar j o lo hi n cut)
  (side : Quiet j o lo hi cut d)

include b on side
include cal
end Mouth
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

