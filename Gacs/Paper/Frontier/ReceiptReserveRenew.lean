module

public import Gacs.Paper.Frontier.ReceiptReserveHeard

/-! §19.4. Track genuine dated age deliveries through subsequent physical updates. Distinct ages exclude a stale mark even when the first age duplicates the inherited mark. -/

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

open Caller.Field Loading.Post

def linked (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d : Bool) (base close : Time) :=
  ∀ ⦃w u t⦄, Post.Read j o lo hi i w u t → base ≤ w → t ≤ close →
    (Post.offer j.s (port j o i u) d).age.isSome = true →
      (Post.offer j.s (port j o i u) d).adj = true

structure Delivery (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d : Bool)
    (u t : Time) (n : ℕ) : Prop where
  read : Post.Read j o lo hi i u u t
  hit : (Post.offer j.s (port j o i u) d).age = some n
  touch : (Post.offer j.s (port j o i u) d).adj = true



variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {base cut stop : Time}
include b on

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

