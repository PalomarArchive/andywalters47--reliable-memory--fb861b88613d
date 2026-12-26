module

public import Gacs.Paper.Frontier.DuetStruck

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

/-- For a strike at the start of work, derive the ONE common mask
and a physical predecessor print there, from a started history. -/
def Predecessor : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ (s : Six.Schedule (completed e).window),
    ¬NotEarly e s → ∃ scar, Shield e s scar ∧
      conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e)

/-- Every selected intact Compute pass reads the home observation. -/
def AllHome : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ (s : Six.Schedule (completed e).window)
    {r : Fin 3} (p : Record e r), fitsSix e s r p → p.home =
      Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

