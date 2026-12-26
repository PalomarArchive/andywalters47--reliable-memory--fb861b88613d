module

public import Cone22.Pin

/-! When no previous capture is available, use the measured break in
the service band. The starting date depends only on the actual reading. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option exponentiation.threshold 6000

variable {g : Goal} (j : MachineStage g)

def bookStart (t : Time) : Time := max (200*j.s.high) (t-2*j.s.next.high)

def BlankBook (e : j.New) : Prop :=
  (¬ ∃ d, RecentStamp j e.x d e.v) ∧
    ∃ x b X z, LastOwner (g:=g) j e.x x b e.v ∧
      Damage.Cluster j e.x (bookStart j e.v) e.v X z ∧
      (z+2000000*j.s.high ≤ b ∨
        (e.v ≤ z+100000000000000*j.s.high ∧
          e.v+600*halfRead j.s ≤ b+(j.s.compute:Time)*j.s.low))

def BlankPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → BlankBook j e → sealedRead (g:=g) j e

abbrev BlankRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → ResetOrigin j e → ¬PostStrike j e → ¬RecentStrike j e →
      ¬ConeRead j e → ¬BlankBook j e → sealedRead (g:=g) j e

def BlankCheck : Prop := BlankPrint ∧ (BlankRest → ConeRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
