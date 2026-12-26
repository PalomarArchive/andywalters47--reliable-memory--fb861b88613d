module

public import Gacs.Paper.Frontier.ReceiptBusWritten
public import Gacs.Paper.Frontier.ReceiptPurgeFlag
public import Gacs.Paper.Frontier.CallerFullPort

/-! §§18.1 and 19.3. Project the actual lower switch onto each generated utility-link write before Process, at every level and in either direction. -/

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

def viewAt (x : ℤ) (u : Time) := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)

variable (route : Route a j fromRow intoRow k .util lo hi)
  (on : n < j.s.Q) (low : lo ≤ u) (last : t ≤ hi)
  (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
include route on low last call

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

