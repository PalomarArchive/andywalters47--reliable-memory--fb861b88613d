module

public import Gacs.Paper.Frontier.DuetNoRelapse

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

/-- End-to-end protection against disappearance. No upper bound
on the interval from the last activation to the actual capture. -/
def LongGuard : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b : Time} {d : Bool}
      {mask : Fin 2 → ℕ}, FirstShield (g:=g) j o t mask → Dry (g:=g) j o t →
    LastOwner (g:=g) j o x b t → cohort j.r j.h o t →
    2*j.s.high ≤ a → a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    b = a+1200*(j.s.Q:Time)*j.s.high → Cradle.Splice.Voted j o a w d →
    Ridge.NoLoss (g:=g) j o w t mask

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

