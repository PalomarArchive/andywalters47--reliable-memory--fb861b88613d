module

public import Reach22.Result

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

/-- A prior stamp or a long book and an intermediate strike,
with no later stamp even at the owner's date. -/
def Cross (j : MachineStage g) (e : j.New) : Prop :=
  ∃ x b c X z, LastOwner (g:=g) j e.x x b e.v ∧
    (RecentStamp j e.x c e.v ∨ (c = bookStart j e.v ∧ c+132*Blank.cycleCost j ≤ b)) ∧
    c < b ∧ Damage.Cluster j e.x c e.v X z ∧
    16*b+halfRead j.s < 16*z ∧ z < b+5000*halfRead j.s ∧
    e.v ≤ b+j.s.next.high+129*Blank.cycleCost j ∧
    ∀ p, b ≤ p → ¬RecentStamp j e.x p e.v

def CrossPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → Cross j e → sealedRead (g:=g) j e

abbrev CrossRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → ¬Cross j e → sealedRead (g:=g) j e

def CrossCheck : Prop := CrossPrint ∧ (CrossRest → ReachRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
