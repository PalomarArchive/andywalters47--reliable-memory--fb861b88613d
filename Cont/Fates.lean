module

public import Cont.Links
public import Cont.Budget

/-! **An untouched base is bare after one round and one life.** The strip is clean and has no conversions. Whatever the row is at its start,
it is bare or settled within `openN`; a settled row leaves, or it is captured with a present word and then stands for one whole
lower period, so at some date of the test. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo c t : Time} {a N : ℕ}

/-- The dates of the correction after a stretch. -/
def tailN {p : Design} {d : ℝ} (j : Stage p d) : ℕ := (splitSpan j.s+1000000000008)*highN j.s

theorem splitEnd_date (i : ℕ) : splitEnd j.s (date a i) = date a (i+tailN j) := by
  rw [date_add]
  unfold splitEnd tailN
  push_cast
  rw [high_cast]

theorem lead_date {m : ℕ} (m3 : highN j.s ≤ m) : date a 0 ≤ leadIn j.s (date a (m+2*highN j.s)) := by
  have e : leadIn j.s (date a (m+2*highN j.s)) = date a (m-highN j.s) := by
    unfold leadIn
    rw [← high_cast,show m+2*highN j.s = (m-highN j.s)+3*highN j.s by omega,date_add]
    push_cast
    exact add_tsub_cancel_right _ _
  rw [e]
  exact date_le.mpr (by omega)

end
end Gacs.Paper.SteadyBirth
