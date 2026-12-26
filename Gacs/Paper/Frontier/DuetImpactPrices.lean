module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactFinalStock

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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

theorem charges (P : Poll (g:=g) j o z q a w dye) (lo : q ≤ b)
    (hi : b ≤ q+600*(j.s.Q:Time)*j.s.high) :
    w+100002*j.s.high ≤ b ∧ b ≤ w+reachSpan j.s ∧
      b+1+3014000000000*j.s.high < w+(j.s.compute:Time)*j.s.low := by
  let M := (j.s.Q:Time)*j.s.high
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have large : 400000000 ≤ j.s.plan.R :=
    Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
  have cap : 6000*j.s.Q < j.s.compute := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (show 6000 < j.s.plan.R by omega)
      ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans (Nat.le_mul_of_pos_right _ p))
  have fee : 4000*M < (j.s.compute:Time)*j.s.low := by
    calc
      _ = 2000*(j.s.Q:Time)*(2*j.s.high) := by unfold M;ring
      _ ≤ 2000*(j.s.Q:Time)*(3*j.s.low) := mul_le_mul_of_nonneg_left
        (limits j.s).2.2.2.2 zero_le
      _ = ((6000*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr cap) (limits j.s).2.2.1
  have before := P.paid
  have after := P.recent
  rw [mul_assoc] at before after hi
  rw [reachSpan,mul_assoc 10000000]
  unfold M at wide fee
  have unit := oneHigh j
  rify at before after hi lo unit wide fee ⊢
  exact ⟨by linarith only [before,lo,unit,wide],by linarith only [hi,after,wide,unit],
    by linarith only [hi,after,wide,unit,fee]⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

