module

public import Debit22.Result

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

/-- The same marked home address at an actual zero to U−1 switch.
Away from damage charge the output after z. On any pitch, charge
the actual input at or after w. Both output deadlines are inclusive. -/
def MarkedReverse (j : MachineStage g) (o : ℤ) (z w : Time) : Prop :=
  ∃ i < j.s.Q, ∃ u v, let y := pitch j o i
    PhysicalRead j.A y u v ∧ switch j.h y v ∧
    belonging j.A o y u ∧ belonging j.A o y v ∧
    (j.data y u).core.val.doomed = true ∧ (j.data y v).core.val.doomed = true ∧
    Fifteen.reverseCut (j.data y u).core.val.age (j.data y v).core.val.age ∧
    v ≤ w+100000000000000*j.s.high ∧
    ((z < v ∧ ∀ p ∈ Set.Icc z (w+100000000000000*j.s.high),
       Fourteen.guard j.M j.h y p true) ∨ w ≤ u)

/-- Any last stamp, including a vacant print. No claim of prior occupancy. -/
def Recall (j : MachineStage g) (e : j.New) : Prop :=
  ∃ c X h r, LastStamp j e.x c e.v ∧ Damage.Hit j e.x c e.v X h ∧
    c ≤ r ∧ GapDates j e.x r e.v ∧ 16*r ≤ 16*h+halfRead j.s ∧
    ¬RetirementHit j e.x c r e.v ∧
    ¬MarkedReverse j e.x (max c (h-40*j.s.high)) (max r h+60000000*j.s.high)

def RecallPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → Recall j e → sealedRead (g:=g) j e

abbrev RecallRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → ¬DryVacant j e → ¬Shoulder j e → ¬Phase j e → ¬Twin j e → ¬Wake j e → ¬Pace j e → Break j e → ¬Spring j e → ¬Debit j e → ¬Recall j e → sealedRead (g:=g) j e

def RecallCheck : Prop := RecallPrint ∧ (RecallRest → DebitRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
