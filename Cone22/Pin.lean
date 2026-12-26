module

public import Recent22.Pin

/-! A late strike is allowed to damage the first home entrant.
The two time bounds pay visibility at all arrivals and young age at the actual read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option exponentiation.threshold 6000

variable {g : Goal} (j : MachineStage g)

def ConeRead (e : j.New) : Prop :=
  ∃ c X z x b, LastStamp j e.x c e.v ∧ Damage.Cluster j e.x c e.v X z ∧
    LastOwner (g:=g) j e.x x b e.v ∧ c < b ∧ e.v ≤ z+100000000000000*j.s.high ∧
    e.v+600*halfRead j.s ≤ b+(j.s.compute:Time)*j.s.low

def ConePrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ConeRead j e → sealedRead (g:=g) j e

abbrev ConeRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → sealedRead (g:=g) j e

def ConeCheck : Prop := ConePrint ∧ (ConeRest → RecentRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
