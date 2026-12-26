module

public import Gacs.Paper.Frontier.ReceiptReserveRoute

/-! §§18.1–2. At a real aperture, each reserved part of the preceding interval supports a dated delivery. One old-stamp bound suffices for either slot. -/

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

structure Run (j : Stage a.design δ) (o : ℤ) (lo hi : Time) (i : ℕ) (k : Bool)
    (start finish : Time) (head : ℕ) (beginAt endAt base stop : Time) : Prop where
  path : Corridor a j o k start finish head beginAt endAt
  first : lo ≤ beginAt
  entered : beginAt + j.s.high ≤ base
  reserve : Window j o lo i base stop
  through : stop ≤ endAt
  last : endAt ≤ hi
  young : heightAt j o i stop < j.s.compute

variable (service : Run a j o lo hi i k start finish head beginAt endAt base stop)

include service
theorem windowDates :
    beginAt ≤ base ∧ base ≤ middle j.s base ∧ middle j.s base ≤ nextBase j.s base ∧
      nextBase j.s base ≤ finishAt j.s base ∧ finishAt j.s base ≤ stop ∧ stop ≤ endAt := by
  obtain ⟨x,y,z⟩ := phases j.s base
  exact ⟨le_self_add.trans service.entered,x,y,z,service.reserve.time.le,service.through⟩

include b on
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

