module

public import Cross22.Result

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

/-- The long clear window on the actual new reading. -/
def Passage (j : MachineStage g) (e : j.New) : Prop :=
  ∃ d w, j.clearBand e.x d e.v ∧ d+10*j.s.high ≤ w ∧
    Spent (g:=g) j e.x w e.v ∧ e.v ≤ w+2*j.s.next.high ∧
    w+j.s.next.high ≤ e.v+1000000000000000000000000000000*halfRead j.s

/-- Require the actual capture, strictly inside each such window. -/
def PassageCapture : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → ∀ (e : j.New) (d w : Time),
    j.clearBand e.x d e.v → d+10*j.s.high ≤ w →
    Spent (g:=g) j e.x w e.v → e.v ≤ w+2*j.s.next.high →
    w+j.s.next.high ≤ e.v+1000000000000000000000000000000*halfRead j.s →
    ∃ p, w < p ∧ p < e.v ∧ captures j.r j.h e.x p

abbrev PassageRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → ¬Cross j e → ¬Passage j e → sealedRead (g:=g) j e

def PassageCheck : Prop := PassageCapture ∧ (PassageRest → CrossRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
