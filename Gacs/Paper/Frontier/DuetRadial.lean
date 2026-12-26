module

public import Gacs.Paper.Frontier.DuetVisitTests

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

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

open Stage.RecoveryWindow

theorem seedHere (m : belonging j.A o (pitch j o n) t) : Spread.here j o n t := by
  refine ⟨m.2,?_⟩
  have e := m.1
  change o+(n:ℤ)*j.s.B - (Seventeen.row j.A o t n).addr.val*j.s.B = o at e
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  exact mul_right_cancel₀ pos.ne' (show _*(j.s.B:ℤ) = _*(j.s.B:ℤ) by omega)


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

