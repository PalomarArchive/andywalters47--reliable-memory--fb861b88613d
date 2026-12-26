module

public import Gacs.Paper.Frontier.DuetWingSync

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

theorem beforeDry (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (gap : b+20*j.s.high ≤ z) (i : ℕ) (site : i < j.s.Q) :
    deepPast j.s j.L j.h (Nineteen.place j.s o i) b := by
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have open₀ := birth.2
  intro x near s date _ hurt
  have mid : x ∈ Ten.I j.s.next.B o false :=
    protected_pitch site (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near
  have late : s ≤ z := date.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 20) zero_le) _).trans gap)
  have active : Ten.active j.s.next.high 0 s := ⟨by positivity,late.trans hit.2.1.2⟩
  have dist : |y-x| < 4*(j.s.next.B:ℤ) := by
    have a₀ := Ten.in_I.mp hit.1
    have b₀ := Ten.in_I.mp mid
    simp only [Bool.false_eq_true,ite_false] at a₀ b₀
    rw [abs_lt];omega
  have close := (Twenty.grouped j.r j.h open₀ hit ⟨mid,active,hurt⟩ dist).2
  unfold Twenty.narrow at close
  have err := (abs_lt.mp close).2
  have nz := NNReal.coe_nonneg j.s.high
  rify at date gap
  linarith only [date,gap,err,nz]

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

