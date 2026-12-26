module

public import Gacs.Paper.Frontier.ReceiptTransitBody

/-! §18.1. Trace a changed stamp to an actual same-stamp predecessor whenever the pitch differs from that stamp’s home. This is valid even in a disordered stream. -/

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

theorem oldEquals {p : Token}
    (ok : intact a j fromRow intoRow k f u)
    (home : Live.Mail.within j.s p.home)
    (eq : showAt j.s k l (J u i) = some (Drain.packet j.s k l p)) :
    J u i = some p := by
  obtain ⟨b,current,h⟩ := Option.map_eq_some_iff.mp eq
  have same := congrArg (decode j.s k) h
  rw [decode_packet home,decode_packet (legalHome (scopedNow a j ok) current)] at same
  exact current.trans (congrArg some same)

variable (route : Route a j fromRow intoRow k f lo hi) (on : n < j.s.Q)
    (low : lo ≤ u) (last : t ≤ hi) (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
    (start : seedSafe a j fromRow intoRow k f lo hi)
include route on low last call start

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

