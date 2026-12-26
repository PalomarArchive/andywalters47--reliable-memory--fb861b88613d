module

public import Gacs.Paper.Frontier.ReceiptDrainStorage

/-! §18.1. Valid source and target ranges propagate on each physical call. This includes enabled posting and arbitrary receipt acknowledgments or clearings. -/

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

theorem remains {s : Level} {q : Face} {p : Token}
    (on : n < s.Q) (pos : q.addr = Live.Mail.place s k n)
    (old : Scope s.Q (Drain.offset s l n-1) p)
    (eligible : Live.before .guarded q k l (some (Drain.packet s k l p)) k = true) :
    Scope s.Q (Drain.offset s l n) p := by
  obtain ⟨start,stop,passed,_⟩ := old
  refine ⟨start,stop,by omega,?_⟩
  cases l
  · simp [Drain.offset];omega
  have ok := Live.Mail.goes (k:=k) q (fun _ => (p.time,p.bit)) pos
    (show Live.Mail.within s p.home from ⟨start,stop⟩) k
  have yes := of_decide_eq_true (ok.symm.trans eligible)
  simp [Drain.offset,yes]

variable (route : Route a j fromRow intoRow k f lo hi) (on : n < j.s.Q)
    (low : lo ≤ u) (last : t ≤ hi) (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
    (ok : intact a j fromRow intoRow k f u)
include route on low last call ok

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

