module

public import Gacs.Paper.Frontier.RainGlassIncomingGoal
public import Gacs.Paper.Frontier.DuetTransfer

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

/-- This part of the earlier-writer proof needs no hypothesis
about whether the old message was accepted. -/
def Existing : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ s : Six.Schedule (completed e).window,
    ¬NotEarly e s → Prior e → ∃ scar, Shield e s scar ∧
      conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e)

def BirthDemand : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ s : Six.Schedule (completed e).window,
    ¬NotEarly e s → ¬Prior e → Cradle.Glass.Demand g j e.x e.u

def BirthDigits : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ s : Six.Schedule (completed e).window,
    ¬NotEarly e s → ¬Prior e → Cradle.Glass.Demand g j e.x e.u →
    ∃ scar, Shield e s scar ∧ conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

