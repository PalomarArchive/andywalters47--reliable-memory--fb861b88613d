module

public import Gacs.Paper.Frontier.ReceiptReserveMouthClose

/-! §§18.1–19.4. The actual guarded read sees all used data coordinates from the active port and its adjacency pin. The hypotheses refer only to histories ending at the tested cut. -/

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

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (schedule : Agenda j o lo hi n cut)
  (path : Span a j o lo k n start finish head beginAt anchor cut ink)
include b on schedule path

end Mouth
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
