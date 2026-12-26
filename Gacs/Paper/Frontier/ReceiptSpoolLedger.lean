module

public import Gacs.Paper.Frontier.ReceiptSpoolCalendar

/-! §18.1. The interval between consecutive changes admits old observations on arbitrary columns. Only the final receiver is outside the stored label row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Spool
open Mark
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {src dst : ℕ → ℤ} {k l : Bool} {f : Live.Field} {lo hi u t : Time} {n : ℕ} {i : ℤ} {r : ℤ → Mark}
local notation "Cells" => ClearLine.physical j.s src dst
local notation "J" => journal a j src dst k f
local notation "X" => sight a j

variable (route : Route a j src dst k f lo hi)
  (seed : seedSafe a j src dst k f lo hi)
  (price : LeadPrice a j src dst k f lo hi)


variable {v w : Time}

/-- Pending calls keep the permission earned at their own earlier read.
This records the consequence of the rule on those calls, not a hypothesis
about the relative speed of neighbours. -/
def Ledger (src dst : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi v : Time) :=
  ∃ r, Chart j.s.Q (journal a j src dst k f v) r ∧
    ∀ i, inside j.s.Q i → ∀ u t, lo ≤ u → u ≤ v → v < t → t ≤ hi →
      PhysicalRead j.A (ClearLine.physical j.s src dst i) u t →
      Writes j.s.Q i r (update j.s.Q i (r i) (journal a j src dst k f t i))

theorem noChange (start : v ≤ u) (last : u ≤ t)
    (between : ∀ w, v < w → w < t → ¬switch j.h (Cells i) w)
    (real : J u i ≠ J v i) : switch j.h (Cells i) u ∧ u=t := by
  have hit : j.h (Cells i) u ≠ j.h (Cells i) v :=
    fun eq => real (congrArg (probe a j k f i) eq)
  obtain ⟨w,after,prior,changed,_,_⟩ := firstExit (x:=Cells i)
    (P:=fun z => z = j.h (Cells i) v) j.ground.regular.right j.ground.regular.finite
    start rfl hit
  have eq := (prior.trans last).eq_or_lt.resolve_right (fun e => between w after e changed)
  have old : w = u := prior.antisymm (last.trans_eq eq.symm)
  exact ⟨old ▸ changed,old.symm.trans eq⟩

include route seed price
variable (last : t ≤ hi)
    (between : ∀ i, inside j.s.Q i → ∀ w, v < w → w < t → ¬switch j.h (ClearLine.physical j.s src dst i) w)
    (current : Chart j.s.Q (journal a j src dst k f v) r)
    (promised : ∀ i, inside j.s.Q i → ∀ u t, lo ≤ u → u ≤ v → v < t → t ≤ hi →
      PhysicalRead j.A (ClearLine.physical j.s src dst i) u t →
      Writes j.s.Q i r (update j.s.Q i (r i) (journal a j src dst k f t i)))
include last between current promised

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime





