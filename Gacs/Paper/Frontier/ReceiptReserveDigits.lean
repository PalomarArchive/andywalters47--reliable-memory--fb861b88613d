module

public import Gacs.Paper.Frontier.ReceiptReserveTaking

/-! §§18.1–2 and 19.4. Either physical bit reaches and stays in its intended receiver while listening, from repeated sends of a stable donor on the recent interval. Old label bounds and the explicit order exception remain. -/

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
open Live.Mail Live.Mail.Drain
local notation "Pin" => Drain.offset j.s true n-1
local notation "Timeline" => journal a j Donor Host k f
include b on service

def unaltered (j : Stage D δ) (o : ℤ) (d : Bool) (i : ℕ) (base endAt : Time) (h value : Bool) :=
  ∀ t ∈ Set.Icc base endAt,
    (Post.memory j (Post.body j o d) i t).narrow (Slot.box Slot.util h) = value

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

