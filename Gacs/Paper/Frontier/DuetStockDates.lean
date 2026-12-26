module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetDateStock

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


open Spread
variable {m : ℕ} {dir : Bool}


theorem stockWidth (j : MachineStage g) : 160000000000000000 ≤ j.s.Q := by
  have large : 400000000 ≤ j.s.plan.R :=
    Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
  calc
    _ = 400000000^2 := by decide
    _ ≤ j.s.plan.R ^ 2 := Nat.pow_le_pow_left large _
    _ ≤ j.s.Q := Nat.pow_le_pow_right (by omega) (show 2 ≤ j.s.n+2 by omega)

/-- Size reserves for inspecting a bounded number of recent switches.
The date q is chosen before the final old-stock exclusion date. -/
theorem stockDates (stock : LastStock (g:=g) j o b t q n)
    (date : w+1033*(j.s.Q:Time)*j.s.high = b) :
    w+100002*j.s.high ≤ q ∧ q ≤ w+reachSpan j.s ∧
    q+9000000000*j.s.high < w+(j.s.compute:Time)*j.s.low ∧
    100000*j.s.high ≤ 600*(j.s.Q:Time)*j.s.high := by
  let M := (j.s.Q:Time)*j.s.high
  have big := stockWidth j
  have wide : 10000000000*j.s.high ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 10000000000 ≤ j.s.Q by omega)) zero_le
  have old : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
  have large : 400000000 ≤ j.s.plan.R :=
    Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
  have cap : 3000*j.s.Q < j.s.compute := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (show 3000 < j.s.plan.R by omega)
      ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans (Nat.le_mul_of_pos_right _ p))
  have fee : 2000*M < (j.s.compute:Time)*j.s.low := by
    calc
      _ = 1000*(j.s.Q:Time)*(2*j.s.high) := by unfold M;ring
      _ ≤ 1000*(j.s.Q:Time)*(3*j.s.low) := mul_le_mul_of_nonneg_left
        (limits j.s).2.2.2.2 zero_le
      _ = ((3000*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr cap) (limits j.s).2.2.1
  have hi := stock.before
  have lo := stock.after
  rw [old] at hi
  rw [mul_assoc] at date
  change w+1033*M = b at date
  rw [reachSpan,mul_assoc 10000000,mul_assoc 600]
  change _ ∧ _ ≤ w+10000000*M ∧ _ ∧ _ ≤ 600*M
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  refine ⟨?_,?_,?_,?_⟩ <;> rify at pos wide date hi lo fee ⊢ <;>
    linarith only [pos,wide,date,hi,lo,fee]

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

