module

public import Ports.Prior
public import Ports.Lone
public import Ports.Moment

/-! CLAUDE_1, 24 December 2026. §§19.4, 21.1. The receiver's own columns under the common mask. The mask that serves
the neighbours also leaves the receiver every column which the last count reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open WorkBand.Cycle.Shelter.Duet
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {scar : Fin 2 → ℕ} {v₀ : Time} {y : ℤ}

/-- **The receiver's columns.** Off the common mask every column of the receiver lives through its period. -/
theorem own_columns (init : j.startBirth) (hit : hitAt j.s j.L j.h e.x e.a false y v₀)
    (last : v₀ ≤ e.a+3*j.s.next.high) (cov : Curtain.Broad j e.x v₀ scar e.x) (q : Six.Schedule (completed e).window) :
    Duet.Any.Columns (completed e).window q scar := by
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have act := hit.2.1
  have cover : Curtain.Covers (completed e).window scar := by
    refine cov.covers rfl ?_ ?_ ?_
    · exact last
    · change e.a+3*j.s.next.high < v₀+5*j.s.next.high
      have := act.1
      rify at this ⊢; linarith only [this]
    rw [sub_self,abs_zero]
    positivity
  exact (Duet.Any.shield_of cover q cap).1.columns cap

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.own_columns
