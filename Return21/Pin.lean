module

public import Cover21.Pin
public import Gacs.Paper.Frontier.DuetLatestGoal

/-! §20.3. A last return after a real gap with a preceding non-Mark.
The physical time bound ends strictly before Compute. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

structure ReturnWindow (w v : Time) : Prop where
  ready : 1200*j.s.high ≤ w
  absent : ∀ dye, ¬Splice.Mark j o w dye (12000*j.s.Q)
  clear : ∀ q, q ≤ v → w ≤ q+2*j.s.high →
    ∀ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s o i) q

structure FreshSource (w : Time) (X : ℤ) (b v : Time) : Prop extends ReturnWindow j o w v where
  paid : w+1200*(j.s.Q:Time)*j.s.high ≤ b
  owner : LastOwner (g:=g) j o X b v

def FreshReturn (v : Time) : Prop :=
  ∃ (w : Time) (X : ℤ) (b : Time), FreshSource j o w X b v ∧
    v+1033*(j.s.Q:Time)*j.s.high < b+(j.s.compute:Time)*j.s.low

def LateOwner (v : Time) : Prop :=
  ∀ d w, EarlyWindow j o d w v →
    ∃ X b, LastOwner (g:=g) j o X b v ∧ w+1200*(j.s.Q:Time)*j.s.high ≤ b ∧
      b+(j.s.compute:Time)*j.s.low ≤ v+1033*(j.s.Q:Time)*j.s.high

def FreshPrint : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, FreshReturn j e.x e.v → sealedRead (g:=g) j e

abbrev ReturnRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      EarlyCover j e.x e.v → ¬ FreshReturn j e.x e.v → LateOwner j e.x e.v →
      sealedRead (g:=g) j e

def ReturnGoal : Prop := FreshPrint ∧ (ReturnRest → CoverRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
