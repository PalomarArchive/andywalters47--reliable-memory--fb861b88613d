module

public import Reset21.Pin
public import Fork21.Cluster

/-! The real last return is at least 2000M beyond the cluster anchor.
The caller owes the same impression outside this elapsed interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option exponentiation.threshold 6000

variable {g : Goal} (j : MachineStage g)

def PostStrike (e : j.New) : Prop :=
  ∃ c X z x b, LastStamp j e.x c e.v ∧ Damage.Cluster j e.x c e.v X z ∧
    LastOwner (g:=g) j e.x x b e.v ∧ z+2000*halfRead j.s ≤ b

def PostPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → PostStrike j e → sealedRead (g:=g) j e

abbrev PostRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → sealedRead (g:=g) j e

def PostCheck : Prop := PostPrint ∧ (PostRest → ResetRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
