module

public import Gacs.Paper.Frontier.DuetRegistered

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

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

/-- At the last strike the decoder's own protected columns
pay for all observers after z−20H, including neighbouring grants.
The cut may be any earlier date before the actual capture. -/
def LastCone : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {z w t h : Time} {i : ℕ},
    j.startNear o t → hitAt j.s j.L j.h o 0 false y z →
    j.cleanStrip o i Curtain.radius 0 t →
    2*j.s.high ≤ w → h ≤ t → h ≤ w+reachSpan j.s →
    h ≤ z+100000000*j.s.high →
    ∀ k < j.s.Q, ∀ v, w < v → arrives j.s i k v h → viewed j.A (pitch j o k) v

def LastPrinted : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z : Time} {mask : Fin 2 → ℕ},
    FirstShield (g:=g) j o t mask →
    j.startBirth → j.startNear o t → captures j.r j.h o t → hitAt j.s j.L j.h o 0 false y z →
    t ≤ z+100000000*j.s.high →
    OlderRoute (g:=g) j o t ∨ ∃ d, Letters (g:=g) j o t d mask

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

