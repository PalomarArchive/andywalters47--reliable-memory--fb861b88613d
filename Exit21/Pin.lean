module

public import Fork21.Pin

/-! Under the unchanged ForkRest flags, the same occupied last stamp
and each gap require a retirement hit or repeated physical departures
not accounted for by a final ordinary death charge. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open Stage WorkBand WorkBand.Cycle
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

structure ExceptionalExit (x : ℤ) (u t : Time) : Prop where
  called : PhysicalRead j.A x u t
  before : u < t
  after : t < u+j.s.high
  here : belonging j.A o x u
  gone : ¬Seventeen.member j.A x t
  ending : Control.ending (j.readControl x u)
  doomed : (Control.cells (j.readControl x u)).center.doomed = true
  unusual : j.dieLeft x u ≠ 1 ∨ braced (Seventeen.neighborsAt j.A x u)

def ExitIn (w : Time) :=
  ∃ x u t, u ∈ Set.Icc w (w+terminalSpan j.s) ∧ ExceptionalExit j o x u t

structure ExitSuffix (r v : Time) : Prop where
  terminal : TerminalSuffix j o r v
  repeated : ∀ w, rightStart j.s r ≤ w →
    w+terminalSpan j.s+32*j.s.high ≤ r+Nineteen.lookback j.s → ExitIn j o w

def ExitFork (e : j.New) : Prop :=
  ∀ c, LastStamp j e.x c e.v → j.U.L.present (RawPrint j e.x c) →
    ∀ r, c ≤ r → GapDates j e.x r e.v →
      RetirementHit j e.x c r e.v ∨ ExitSuffix j e.x r e.v

def ExitGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e

abbrev ExitRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → DamageFork j e → ExitFork j e → sealedRead (g:=g) j e

def ExitCheck : Prop := ExitGoal ∧ (ExitRest → ForkRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
