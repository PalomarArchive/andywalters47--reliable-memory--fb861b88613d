module

public import Gacs.Paper.Frontier.ReceiptPreserveQuiet

/-! §19.4. The dated active or silent evidence applies even to a stale initial stop. Include the actual bits on an arbitrary closed lane for the error count. -/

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

def doneAt {D : Design} (j : Stage D δ) (o : ℤ) (cut : Time) (d : Bool) : Ribbon.Ink :=
  fun i m => Post.digit j o i cut d (decide (m = Slot.box Slot.util true))

theorem saved (lane : Bool) :
    doneAt j o cut d i (Slot.box Slot.util lane) = Post.digit j o i cut d lane := by
  cases lane <;> rfl

variable (b : Stretch j o lo hi k) (on : i < j.s.Q) (cal : Agenda j o lo hi n cut)
include b cal

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

