module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactFreshSide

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

/-- 56,000,001 dwells of clear history suffice to read the
center. The print is later by at least 600Q dwells. -/
theorem cleanAfter (_P : Poll (g:=g) j o z q a w dye)
    (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+600*(j.s.Q:Time)*j.s.high ≤ w) (wv : w ≤ v) (last : v ≤ t) :
    Nineteen.reserve j.s j.L j.h o v := by
  have phase : 3*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans
      (le_add_self.trans (Stage.Closed.look_margin _))
  have open₀ := birth.2
  rintro u short edge ⟨l,mid,hurt⟩
  have recent : Ten.active j.s.next.high 0 u := by
    have hi := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
    refine ⟨by positivity,?_⟩
    rw [zero_add]
    refine edge.trans ((add_le_add (last.trans birth.1) phase).trans ?_)
    rw [←two_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have dist : |y-l| < 4*(j.s.next.B:ℤ) := by
    have a₀ := Ten.in_I.mp hit.1
    have b₀ := Ten.in_I.mp mid
    simp only [Bool.false_eq_true,ite_false] at a₀ b₀
    rw [abs_lt];omega
  have close := (Twenty.grouped j.r j.h open₀ hit ⟨mid,recent,hurt⟩ dist).2
  unfold Twenty.narrow at close
  have err := (abs_lt.mp close).1
  have wide := width j
  have pos := positive j
  rw [mul_assoc] at after
  rify at short after wv wide pos ⊢
  linarith only [err,short,after,wv,wide,pos]
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

