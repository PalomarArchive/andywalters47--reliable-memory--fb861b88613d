module

public import Barrier21.Pin
public import Cover21.Pin
public import Gacs.Paper.Frontier.DuetLatestGoal

/-! A distant strike requires an empty interval for the entire home and
a later restart. Every sufficiently late AfterGap has a localized source. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option exponentiation.threshold 6000

variable {g : Goal} (j : MachineStage g) (o : ℤ)

def blankStart (s : Level) (r : Time) := r+5000000*halfRead s
def blankEnd (s : Level) (r : Time) := r+7000000*halfRead s

def ResetBlank (r : Time) : Prop :=
  ∀ t ∈ Set.Icc (blankStart j.s r) (blankEnd j.s r), ∀ y, ¬ belonging j.A o y t

def ResetSource : Prop :=
  ∀ y z, 3*j.s.high ≤ z → AfterGap (g:=g) j o y z →
    (∃ Y p, |Y-y| ≤ 6*(j.s.B:ℤ) ∧ z < p+6*j.s.high ∧ p ≤ z+3*j.s.high ∧ j.h Y p ∈ j.L.L.bad) ∨
    (j.physicalConversion o z ∧ ∃ t, t < z ∧ z < t+j.s.high ∧ TerminalRead j o y t z)

def ResetOrigin (e : j.New) : Prop :=
  ResetSource j e.x ∧ ∀ c r, LastStamp j e.x c e.v → FirstGap j e.x c r e.v →
    EarlyStrike j e.x c r ∨ (DistantStrike j e.x r e.v ∧ ResetBlank j e.x r ∧
      ∃ x z, blankEnd j.s r < z ∧ LastOwner (g:=g) j e.x x z e.v)

def ResetGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e

abbrev ResetRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → sealedRead (g:=g) j e

def ResetCheck : Prop := ResetGoal ∧ (ResetRest → BarrierRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
