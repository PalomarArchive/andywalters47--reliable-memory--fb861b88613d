module

public import Break22.Result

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

/-- At an actual last-stock choice the paid band can fail only at a
real exit. A recovered cohort can also retire during the first sweep. -/
def SpringObstruction (j : MachineStage g) (o : ℤ) (b z t : Time) : Prop :=
  ∃ q n, Shoulder.Pick j o b z t q n ∧
    (ExitIn j o (q+1) ∨ ∃ a, q+1+6600000000*j.s.high ≤ a ∧
      a ≤ q+1+3000000000000*j.s.high ∧
      Phase.HoldTest.departure j o a (clockDate j.s a (sweepCost j.s+8)))

/-- An arbitrary eligible lower date c. Its own history need not contain
a candidate or capture. The unstamped suffix begins at b. -/
def Spring (j : MachineStage g) (e : j.New) : Prop :=
  ∃ x b c X z, LastOwner (g:=g) j e.x x b e.v ∧ Damage.Cluster j e.x c e.v X z ∧
    4*j.s.high < c ∧ c+200010*j.s.high ≤ b ∧ e.v ≤ c+2*j.s.next.high ∧
    b ≤ z+2000000*j.s.high ∧ 16*z ≤ 16*b+halfRead j.s ∧
    (∀ p, b ≤ p → ¬RecentStamp j e.x p e.v) ∧ ¬SpringObstruction j e.x b z e.v

def SpringPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → Spring j e → sealedRead (g:=g) j e

abbrev SpringRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → sealedRead (g:=g) j e

def SpringCheck : Prop := SpringPrint ∧ (SpringRest → BreakRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
