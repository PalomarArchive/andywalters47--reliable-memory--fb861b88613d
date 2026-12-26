module

public import Dawn22.Result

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

/-- A paid launch and a genuine three-dwell cohort starting in its window. -/
def SpanLaunch (j : MachineStage g) (o : ℤ) (w W : Time) : Prop :=
  w+20000000000*j.s.high ≤ W ∧ W ≤ w+BreakCost j.s ∧ ¬ExitIn j o W ∧
    ∃ a, W+6600000000*j.s.high ≤ a ∧ a ≤ W+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc a (a+3*j.s.high), Nineteen.cohort j.r j.h o z

/-- On each eligible long clear spent interval, one launch has a paid
cohort and a physical departure preceded by a continuous whole row. -/
def SpanWindow (j : MachineStage g) (e : j.New) : Prop :=
  ∀ d w, j.clearBand e.x d e.v → d+10*j.s.high ≤ w → Spent (g:=g) j e.x w e.v →
    e.v ≤ w+2*j.s.next.high → w+j.s.next.high ≤ e.v →
      ∃ W, SpanLaunch j e.x w W ∧
        ∃ a r, W+6600000000*j.s.high ≤ a ∧ a ≤ W+3000000000000*j.s.high ∧
          r+2*BreakCost j.s = a+j.s.next.high ∧ r ≤ e.v ∧
          Phase.HoldTest.departure j e.x a r

def SpanGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e

abbrev SpanRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → sealedRead (g:=g) j e

def SpanCheck : Prop := SpanGoal ∧ (SpanRest → DawnRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
