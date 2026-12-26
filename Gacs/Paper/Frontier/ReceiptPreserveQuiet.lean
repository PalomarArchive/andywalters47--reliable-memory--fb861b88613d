module

public import Gacs.Paper.Frontier.ReceiptReserveMouthCommon
public import Gacs.Paper.Frontier.ReceiptPreserveToken

/-! §19.4. A silent port needs an expiry bound only for a latch still open at the seed and a pitch that is actually consumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Loading Loading.Post
namespace Preserve
variable {s : Level} {r : ℕ}
set_option maxRecDepth 2400
open Reserve.Mouth
open Live.Desk
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
  {x o : ℤ} {u w t lo hi cut : Time} {i n k : ℕ} {d h : Bool} {base : Fin 2 → ℕ}
  {ink : Ribbon.Ink}
local notation "localCell" => Post.memory

def hush {D : Design} (j : Stage D δ) (o : ℤ) (lo hi cut : Time) (i : ℕ) (d : Bool) :=
  ((Post.memory j o i lo).latch.port d).atAge + Live.quiet j.s ≤ Live.margin j.s ∧
    ∀ ⦃w u t⦄, Post.Read j o lo hi i w u t → t ≤ cut →
      (Post.offer j.s (Post.port j o i u) d).age.isSome = true →
        heightAt j o i u + Live.quiet j.s ≤ Live.margin j.s

variable (b : Stretch j o lo hi k) (on : i < j.s.Q) (cal : Agenda j o lo hi n cut)
    (off : hush j o lo hi cut i d) (hearing : (Post.memory j o i lo).latch.receiving = true)
include b on off

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

