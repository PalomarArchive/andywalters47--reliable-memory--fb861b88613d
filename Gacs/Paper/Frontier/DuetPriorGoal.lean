module

public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.GuardPrintErased
public import Gacs.Paper.Frontier.DuetLateWriter
public import Gacs.Paper.Frontier.DuetOldSurvey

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

/-- A structural predecessor is enough, even if decoding rejected the
upper word or its kind was vacant. -/
def Prior (e : j.Task) : Prop :=
  ∃ (n : ℕ) (k w : Time), (n:Time)+1 = e.u ∧
    Nineteen.last j.r j.h e.x k n ∧ currentWord j.r j.h e.x w k

/-- A prior terminal cut, stopped before any late loss of local guards. -/
structure Cut (e : j.Task) (w z b : Time) : Prop where
  link : Linked e w z
  cost : 3*j.s.high ≤ w
  dry : j.clearBand e.x (leadIn j.s w) (e.u-18*j.s.high)
  stop : b+18*j.s.high ≤ e.u
  active : ∃ p : j.Pending, p.y = e.x ∧ p.atDecision w b

def FindCut : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ s : Six.Schedule (completed e).window,
    ¬NotEarly e s → Prior e → ∃ w z b, Cut e w z b

def Stays : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    {w z b}, Cut e w z b → captures j.r j.h e.x e.u → j.undoomed e.x b

def Written : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    {w z b}, Cut e w z b → j.undoomed e.x b → ∀ scar, LateBank e b scar

def Transfer : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    {w z b}, Cut e w z b → captures j.r j.h e.x e.u → j.undoomed e.x b → ∀ s : Six.Schedule (completed e).window,
    ∃ scar, Shield e s scar ∧ Carried e b scar

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

