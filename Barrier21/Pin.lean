module

public import Exit21.Pin
public import Fork21.Back

/-! At the first gap after an occupied last stamp, either an actual
nearby hit is early or a distant corridor supplies late mature stock
and a real hit is extremely late. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle
open scoped Classical
noncomputable section
set_option exponentiation.threshold 6000

variable {g : Goal} (j : MachineStage g) (o : ℤ)
structure FirstGap (c r v : Time) : Prop extends GapDates j o r v where
  after : c ≤ r
  first : ∀ u, c ≤ u → GapDates j o u v → r ≤ u

def EarlyStrike (c r : Time) :=
  ∃ X q, j.reach o X ∧ c < q+8*j.s.high ∧ q ≤ r+7000000000*j.s.high ∧ j.h X q ∈ j.L.L.bad

def corridor (s : Level) (o : ℤ) (D : Bool) :=
  Locus.ray s (o+(Twelve.center s-256*sign D)*s.B) D

def ReturnStock (X : ℤ) (r v : Time) :=
  ∃ D, (∀ k ≤ 120, 30*(j.s.B:ℤ) ≤ |X-(corridor j.s o D).place k|) ∧
    ∃ i ≤ 120, ∃ t, r+900000000*halfRead j.s < t ∧ t ≤ v ∧
      Damage.Stock j o ((corridor j.s o D).place i) t (15000000*j.s.Q)

def DistantStrike (r v : Time) :=
  ∃ X q, j.reach o X ∧ r+100000000*halfRead j.s < q ∧ q ≤ v+3*j.s.high ∧
    j.h X q ∈ j.L.L.bad ∧ ReturnStock j o X r v

def ReturnBarrier (e : j.New) : Prop :=
  ∀ c, LastStamp j e.x c e.v → j.U.L.present (RawPrint j e.x c) →
    ∃ r, FirstGap j e.x c r e.v ∧ (EarlyStrike j e.x c r ∨ DistantStrike j e.x r e.v)

def BarrierGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e → ReturnBarrier j e

abbrev BarrierRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e →
      ReturnBarrier j e → sealedRead (g:=g) j e

def BarrierCheck : Prop := BarrierGoal ∧ (BarrierRest → ExitRest)
end
end Gacs.Paper.Frontier.Cradle.Glass
