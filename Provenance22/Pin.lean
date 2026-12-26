module

public import Blackout22.Result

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

/-- For every genuine last stamp the earlier clear interval would
force a physically occupied word. A link therefore locates actual
damage in the short interval around that stamp. -/
def Provenance (j : MachineStage g) (e : j.New) : Prop :=
  ∀ c, LastStamp j e.x c e.v →
    j.s.next.high < c+3*j.s.high ∧
    (j.clearBand e.x (c-j.s.next.high+200*j.s.high) c →
      j.U.L.present (RawPrint j e.x c)) ∧
    ((∃ r, FirstGap j e.x c r e.v ∧ EarlyStrike j e.x c r) ∨
      (linkedDates j.r j.h e.x c e.v ∧ RawPrint j e.x c = j.U.L.vacancy.vac ∧
        ∃ X q, j.reach e.x X ∧ c < q+23*j.s.high ∧ q ≤ c+3*j.s.high ∧
          j.h X q ∈ j.L.L.bad ∧ (q ≤ c → X ∉ Ten.I j.s.next.B e.x false)))

def ProvenanceGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → ¬Cross j e → ¬Passage j e → Blackout j e → Provenance j e

abbrev ProvenanceRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → ¬Dawn j e → SpanWindow j e → ¬Onset j e → Delay j e → ¬Reach j e → ¬Cross j e → ¬Passage j e → Blackout j e → Provenance j e → sealedRead (g:=g) j e

def ProvenanceCheck : Prop := ProvenanceGoal ∧ (ProvenanceRest → BlackoutRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
