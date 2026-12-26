module

public import Spent21.Pin

/-! The caller keeps all spent-stock conditions and also receives a uniform
late-stock exclusion for each uninterrupted clear strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

def bandStart (d : Time) : Time := d+attribSpan j.s+56000010*j.s.high

def bandEnd (d : Time) : Time :=
  bandStart j d + ((100*j.s.U+270:ℕ):Time)*j.s.high

def DrySpent (v : Time) : Prop :=
  ∀ d, j.clearBand o d v →
    Spent (g:=g) j o (bandEnd j d+2400*(j.s.Q:Time)*j.s.high) v

def DrySpentGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v

abbrev BandRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → sealedRead (g:=g) j e

def BandGoal : Prop := DrySpentGoal ∧ (BandRest → SpentRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
