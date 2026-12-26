module

public import Loss21.Pin
public import Renewal21.Opening
public import Gacs.Paper.Frontier.DuetChainBridge

/-! After an occupied last strict capture, every loss has either
an actual unanimous retirement followed by damage or a clear suffix
with no mature stock and recurrent terminal members. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

structure FirstHigh (c l h : Time) : Prop where
  start : l+2*j.s.high = c
  strict : c < h
  before : ∀ t ∈ Set.Ico l h, j.belowAt o (j.s.Q/2) t
  high : ¬j.belowAt o (j.s.Q/2) h
  paid : l+(Stage.lead j.s:Time)*j.s.high ≤ h
  strip : WorkBand.Stretch j o l h (j.s.Q/2)
  retire : Doom.agreed j o h

def RetirementHit (c r v : Time) : Prop :=
  ∃ l h, FirstHigh j o c l h ∧ h ≤ r+halfRead j.s ∧
    ∃ y q, j.reach o y ∧ h < q ∧ q ≤ v+3*j.s.high ∧ j.h y q ∈ j.L.L.bad

def rightStart (s : Level) (r : Time) := r+halfRead s+60000000*s.high
def terminalSpan (s : Level) := 3014000000000*s.high

def TerminalIn (w : Time) : Prop :=
  ∃ u ∈ Set.Icc w (w+terminalSpan j.s), ∃ y,
    belonging j.A o y u ∧ Splice.posAge j y u = j.s.U-1

structure TerminalSuffix (r v : Time) : Prop where
  clean : j.clearBand o (r+halfRead j.s+32*j.s.high) v
  stock : Spent (g:=g) j o (rightStart j.s r) v
  fits : rightStart j.s r + terminalSpan j.s + 32*j.s.high ≤ r+Nineteen.lookback j.s
  repeated : ∀ w, rightStart j.s r ≤ w →
    w+terminalSpan j.s+32*j.s.high ≤ r+Nineteen.lookback j.s → TerminalIn j o w

def DamageFork (e : j.New) : Prop :=
  ∀ c, LastStamp j e.x c e.v → j.U.L.present (RawPrint j e.x c) →
    ∀ r, c ≤ r → GapDates j e.x r e.v →
      RetirementHit j e.x c r e.v ∨ TerminalSuffix j e.x r e.v

def DamageGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e

abbrev ForkRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → sealedRead (g:=g) j e

def ForkGoal : Prop := DamageGoal ∧ (ForkRest → LossRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
