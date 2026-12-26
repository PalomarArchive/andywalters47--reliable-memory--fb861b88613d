module

public import Gacs.Paper.Frontier.Proper
public import Wait.Choose
public import Wait.Joined
public import Wait.Reread
public import Vote.Agreed

/-! CLAUDE_1, 23 December 2026. §§19.6–12, 20.2. The case left over by `no_repeat`: both undamaged passes
order the upper letter to leave. Then every column away from the scar wipes both Hold rails, so the next
capture cannot show the old occupied letter. This file only states the goal. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge

/-- Two undamaged passes with one input that orders the letter to leave exclude the repeated read. -/
def QuitGoal : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {u v w z : Time} {q : j.RecoveryWindow},
    j.startBirth → ∀ {e : j.Pending}, Reread e u z w v q → w ≤ e.v →
    ∀ (s : Six.Schedule q) (m : Fin 3) (z₀ : Ten.Input j.U.S),
      j.proper z₀ → z₀.center = e.readAt u →
      (Shelter.Any.issuedBy (g:=g) z₀).kind = .vac →
      (∀ r, r ≠ m → ∃ p : Duet.Any.Record q r, Duet.Any.fitsSix q s r p ∧ p.vote.arg = z₀) → False

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
