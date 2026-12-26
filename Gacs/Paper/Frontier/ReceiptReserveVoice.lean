module

public import Gacs.Paper.Frontier.ReceiptReserveSafety

/-! §19.4. At a genuine guarded closing read with active recent service, two independently scheduled channels force a visible, touching peer when the source stays unretired. No initial heard age, adjacency or retirement bit is presumed. -/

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
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

open ClearLine Caller.Field
variable {k : Bool} {f : Live.Field} {base stop edge start finish : Time} {n : ℕ}
local notation "Donor" => indices a j (Post.body j o (!k)) k
local notation "Host" => indices a j o k

variable {beginAt endAt : Time} {head : ℕ}

variable (service : Run a j o lo hi i k start finish head beginAt endAt base stop)

structure Ready (j : Stage a.design δ) (o : ℤ) (k : Bool) (f : Live.Field)
    (beginAt base endAt : Time) : Prop where
  seed : historyAt a j o k f beginAt base endAt
  clear : ¬trouble a j o k f beginAt endAt

include b on service

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

