module

public import Gacs.Paper.Frontier.DuetPairDelivered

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

/-- Real strike in the last 1200Q upper dwells, or no direct hit.
The surviving column on the far side pins the high sheet on an
earlier, unstruck date. All arguments are on the same started path. -/
def FirstLateBank : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time},
    j.startBirth → j.startNear o t → captures j.r j.h o t →
    (∀ y z, hitAt j.s j.L j.h o 0 false y z →
      t ≤ z+1200*(j.s.Q:Time)*j.s.high) →
    OlderRoute (g:=g) j o t ∨
    ∃ a w d, w+1833*(j.s.Q:Time)*j.s.high = t ∧
      a+267*j.s.high < w ∧ Cradle.Splice.Voted j o a w d

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

