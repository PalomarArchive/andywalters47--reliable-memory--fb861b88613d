module

public import Pace22.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

namespace HoldTest

/-- A real, synchronized member loss, preceded by a whole linked cohort
that includes any straddling cells, and charged at the actual input. -/
def departure (j : MachineStage g) (o : ℤ) (a t : Time) :=
  ∃ v, a+3*j.s.high < v ∧ v ≤ t ∧
    (∀ q ∈ Set.Ico a v, Nineteen.cohort j.r j.h o q) ∧
    ∃ k < j.s.Q, ∃ u, let y := Nineteen.place j.s o k
      a+2*j.s.high < u ∧ switch j.h y v ∧ PhysicalRead j.A y u v ∧
      belonging j.A o y u ∧ ¬Seventeen.member j.A y v ∧
      Control.ending (j.readControl y u) ∧ (Control.cells (j.readControl y u)).center.doomed = true

end HoldTest
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase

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

def BreakCost (s : Level) : Time := (bridgeLimit s:Time)*s.high

/-- Physical retirement in every eligible dry spent window, including
when the first recovered row straddles the clock cut. -/
def Break (j : MachineStage g) (e : j.New) : Prop :=
  ∀ d w, j.clearBand e.x d e.v → d+10*j.s.high ≤ w → e.v ≤ w+2*j.s.next.high →
    w+j.s.next.high ≤ e.v+BreakCost j.s → Spent (g:=g) j e.x w e.v →
      ExitIn j e.x w ∨ ∃ a r, w+6600000000*j.s.high ≤ a ∧ a ≤ w+3000000000000*j.s.high ∧
        r+2*BreakCost j.s = a+j.s.next.high ∧ r ≤ e.v ∧ Phase.HoldTest.departure j e.x a r

def BreakGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e

abbrev BreakRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → sealedRead (g:=g) j e

def BreakCheck : Prop := BreakGoal ∧ (BreakRest → PaceRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
