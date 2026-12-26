module

public import Gacs.Paper.Frontier.ReceiptReserveDigits
public import Gacs.Paper.Frontier.ReceiptReserveVoice

/-! §19.4. Closing uses the pre-switch decision. Kept lanes preserve the last listened bit and rejected lanes are cleared. No requirement about timing of the other endpoint enters this calculation. -/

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


open Caller.Field Loading.Post
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
section
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

open ClearLine Caller.Field
variable {k : Bool} {f : Live.Field} {base stop edge start finish : Time} {n : ℕ}
local notation "Donor" => indices a j (Post.body j o (!k)) k
local notation "Host" => indices a j o k

variable {beginAt endAt : Time} {head : ℕ}

variable (service : Run a j o lo hi i k start finish head beginAt endAt base stop)
open Live.Mail Live.Mail.Drain
local notation "Pin" => Drain.offset j.s true n-1
local notation "Timeline" => journal a j Donor Host k f
include b on

theorem closedPaid (hit : Post.closingRead j o lo hi i w u t)
    (big : 1024 ≤ j.s.plan.K) : 4*j.s.Q+5642 < heightAt j o i t := by
  have ready := (Post.stampedBounds hit.2.2).1
  have bound := Post.afterMargin ready big
  have paid : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right j.s.Q big
  have enough : 400000000 ≤ j.s.Q :=
    b.room.trans (Nat.le_of_dvd (by have := (stages j.s).1;omega)
      (dvd_pow_self _ (by omega : j.s.n+2 ≠ 0)))
  rcases le_total w (EarlyStrip.margin j lo) with f|f
  · rcases le_total t (EarlyStrip.margin j lo) with e|e
    · have down := b.sink (k:=2820) on hit.1.start hit.1.before.le hit.1.endAt (by
        rw [Nat.cast_ofNat]; exact e.trans (add_le_add_left hit.1.start _))
      omega
    have down := b.sink (k:=2820) on hit.1.start f (e.trans hit.1.endAt) (by
      rw [Nat.cast_ofNat]; exact add_le_add_left hit.1.start _)
    have mono : heightAt j o i (EarlyStrip.margin j lo) ≤ heightAt j o i t :=
      b.strip.monotone on le_rfl e hit.1.endAt
    omega
  exact bound.trans_le (b.strip.monotone on f hit.1.before.le hit.1.endAt)

end

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
include b on

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

