module

public import Gacs.Paper.Frontier.ReceiptReverseGap
public import Gacs.Paper.Frontier.ReceiptReverseEcho

/-! §18.1. When the preceding sender first re-posts after a two-dwell exposure, no equal stamp can acknowledge it immediately, even if the same age and flag were posted earlier. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

local notation "L" => lane A axis takeAt
variable {b d c a r w : Time} (run : Service A axis takeAt lo hi q)
    (inside : 0 ≤ i ∧ i+1 < q) (first : lo+A.M.P.upper ≤ b)
    (lit : Signal A axis takeAt hi (i+1) b)

variable (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (began : Seven.nextSwitch A.h (axis i) b d) (bound : d ≤ b+A.M.P.upper)
    (next : Seven.nextSwitch A.h (axis i) d t) (ending : t ≤ hi)
    (empty : lane A axis takeAt d i = none)
include run inside first lit ratio began bound next ending empty

theorem shielded (budget : b+A.M.P.upper ≤ hi) (atHome : p.home = i)
    (date : t ≤ v) (high : v ≤ hi) (soon : v ≤ t+A.M.P.lower/16) :
    L v (i+1) ≠ some p := by
  have gap := earlyEnough A ratio
  have service := run.run (i+1) (by omega) (by omega)
  have low := le_self_add.trans first
  obtain ⟨c,n,h⟩ := nextWithin service low budget
  have later := service.separated_calls low n.1 (h.trans budget) lit.begins n.2.1
  rcases le_or_gt t c with e|e
  · have close : v < b+2*A.M.P.lower := by
      refine soon.trans_lt ((add_le_add_left (e.trans h) _).trans_lt ?_)
      rw [add_assoc]
      exact add_lt_add_right gap _
    exact Signal.other lit atHome (began.1.le.trans (next.1.le.trans date)) high close
  have absent := Signal.other lit atHome n.1.le (h.trans budget)
    (h.trans_lt (add_lt_add_right (le_self_add.trans_lt gap) b))
  intro ack
  obtain ⟨r,firstAt,old,found⟩ := echo run (by omega) atHome (low.trans n.1.le)
    n.2.1 absent e.le date high soon ack
  exact noPending run inside first lit ratio began bound next ending empty atHome
    (later.trans firstAt) old found

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

