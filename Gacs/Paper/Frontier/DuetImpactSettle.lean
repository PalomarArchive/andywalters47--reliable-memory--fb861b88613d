module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactReserve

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

/-- A steady full body and one young witness force a settled
decoder read before any further member computation. -/
theorem settleAfter (P : Poll (g:=g) j o z q a w dye)
    (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+600*(j.s.Q:Time)*j.s.high ≤ w)
    (start : w ≤ v) (stop : v+900000000001*j.s.high ≤ t)
    (soon : v+900000000001*j.s.high < w+(j.s.compute:Time)*j.s.low)
    (row : ∀ u ∈ Set.Icc v (v+900000000001*j.s.high), members j.r j.h o u)
    (site : i < j.s.Q) (young : 4*posAge j (pitch j o i) v + 8000000000048 ≤ j.s.Q) :
    ∃ p, w ≤ p ∧ p < w+(j.s.compute:Time)*j.s.low ∧
      candidate j.r j.h o p ∧ patient j.r j.h o p := by
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
  let endAt := v+900000000001*j.s.high
  have room : v ≤ endAt := le_self_add
  have base : w ≤ v := start
  have lowStart := row v ⟨le_rfl,room⟩
  have near := pitch_distance (n:=j.s.Q/2) lowStart.2.1 site _ middle (by omega) (by omega)
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (cleanAfter P birth hit after (start.trans room) stop) (row _ ⟨room,le_rfl⟩)
  have margin : v+settleSpan j.s ≤ y := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨y,start.trans (le_self_add.trans margin),early.trans_lt soon,cand,?_⟩
  intro h hy bound
  have vh := le_of_add_le_add_right (margin.trans bound)
  have hEnd := hy.trans early
  refine ⟨row h ⟨vh,hEnd⟩,?_⟩
  let x := pitch j o (j.s.Q/2)
  have seen : Seventeen.MemberRun j.A x v h := by
    refine ⟨j.ground,vh,fun u range => ((row u ⟨range.1,range.2.trans hEnd⟩).2.2 _ middle).2,?_⟩
    intro u range
    exact (viewAfter birth hit ((P.late after).trans (base.trans range.1))
      ((range.2.trans hEnd).trans stop) middle u le_rfl (lt_add_of_pos_right _ pos)).2
  have drift := j.body_drift seen (n:=900000000001) (by simpa only [Nat.cast_ofNat] using hEnd) (by
    intro y when
    have late := when.2.trans hEnd
    have age := postYoung P birth hit after (base.trans when.1) (late.trans stop)
      (late.trans_lt soon) middle (Sprout.stamped (row y ⟨when.1,late⟩).cohort middle)
    change posAge j x y < j.s.U-1
    exact age.trans_le (by have := Cradle.Glass.half j.s;omega))
  change posAge j x h ≤ posAge j x v + 2*900000000001 + 2 at drift
  change posAge j x v ≤ posAge j (pitch j o i) v + j.s.Q/2 at near
  change 4*posAge j x h ≤ 3*j.s.Q
  omega

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

