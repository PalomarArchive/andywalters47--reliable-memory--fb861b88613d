module

public import Onset22.Result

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

/-- Any last stamp before a last owner has a paid first high.
All hits in that stamp's book are strictly later than the near window. -/
def Delay (j : MachineStage g) (e : j.New) : Prop :=
  ∀ c x b, LastStamp j e.x c e.v → LastOwner (g:=g) j e.x x b e.v → c < b →
    (∀ X z, Damage.Hit j e.x c e.v X z → 16*b+halfRead j.s < 16*z) ∧
    c+130*Blank.cycleCost j ≤ b ∧
    b+130*Blank.cycleCost j < e.v ∧ e.v ≤ b+136*Blank.cycleCost j ∧
    e.v ≤ b+j.s.next.high+3*Blank.cycleCost j ∧
    ∃ l h, FirstHigh j e.x c l h ∧ c+130*Blank.cycleCost j ≤ h ∧ h+2*halfRead j.s ≤ b

def DelayGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e

abbrev DelayRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → sealedRead (g:=g) j e

def DelayCheck : Prop := DelayGoal ∧ (DelayRest → OnsetRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
