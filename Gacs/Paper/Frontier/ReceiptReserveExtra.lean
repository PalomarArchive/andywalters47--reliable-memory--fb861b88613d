module

public import Gacs.Paper.Frontier.ReceiptReserveBehind

/-! §19.4. Budget one more upper dwell between proving freshness at the last link and using a later offer. This also covers a pending observation of an unchanged cell. -/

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

theorem extra : finishAt j.s base + j.s.high ≤ stop := by
  have start := le_self_add.trans service.reserve.warm
  have dates := windowDates a j service
  have later := dates.2.1.trans (dates.2.2.1.trans
    (dates.2.2.2.1.trans dates.2.2.2.2.1))
  by_contra! short
  have cost : stop ≤ base+((15140*j.s.Q+1:ℕ):Time)*j.s.high := by
    refine short.le.trans (le_of_eq ?_)
    rw [span];push_cast;ring
  have limit := pay b on start later (service.through.trans service.last) cost
  have := service.reserve.age
  have := (stages j.s).1
  omega

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


