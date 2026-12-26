module

public import Return21.Pin
public import Gacs.Paper.Frontier.DuetSpentGoal

/-! §20.3. After the strict return case, a non-Mark inside a paid lower
band rules out any sufficiently late stock of the same origin. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

structure BrokenRow (d p v : Time) : Prop where
  dry : j.clearBand o d v
  paid : d+attribSpan j.s+56000010*j.s.high ≤ p
  absent : ∀ dye, ¬Splice.Mark j o p dye (12000*j.s.Q)

def SpentAfter (v : Time) : Prop :=
  ∀ d p, BrokenRow j o d p v → Spent (g:=g) j o (p+2400*(j.s.Q:Time)*j.s.high) v

def NoEarly (v : Time) : Prop :=
  ∀ d p, ¬ EarlyWindow j o d p v

def SpentGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v

abbrev SpentRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      sealedRead (g:=g) j e

def StockGoal : Prop := SpentGoal ∧ (SpentRest → ReturnRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
