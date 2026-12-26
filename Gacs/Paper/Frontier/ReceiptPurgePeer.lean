module

public import Gacs.Paper.Frontier.ReceiptPurgeWire
public import Gacs.Paper.Frontier.CallerPeers

/-! §18.1. Both bits of a registered send use the actual old memory. Ordinary adjacent members supply their physical narrow banks on both floors. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j


variable {p : Token} {base : Time}

open Reserve.Bus Caller.Field Loading.Post
local notation "Bank" => Caller.bank a.frame j.n

open Live.Desk

private theorem readNarrow (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S)
    (d : Bool) (live : (P.cell n (arg.side d)).2.kind = .member) :
    seen ((Caller.Field.portsAt P n arg).side d) (Caller.bank P n (arg.side d)) := by
  cases n with
  | zero => exact bottomSide P arg d live
  | succ n => exact upperSide P arg d live

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

