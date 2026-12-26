module

public import Recall22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk


variable {g : Goal}

/-- Eliminate every near stamped gap without a true earlier retirement.
The last stamp may be occupied or vacant. -/
def Dawn (j : MachineStage g) (e : j.New) : Prop :=
  ∃ c X h r, LastStamp j e.x c e.v ∧ Damage.Hit j e.x c e.v X h ∧
    c ≤ r ∧ GapDates j e.x r e.v ∧ 16*r ≤ 16*h+halfRead j.s ∧
    ¬RetirementHit j e.x c r e.v

def DawnPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → Dawn j e → sealedRead (g:=g) j e

abbrev DawnRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → sealedRead (g:=g) j e

def DawnCheck : Prop := DawnPrint ∧ (DawnRest → RecallRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
