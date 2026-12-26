module

public import Gacs.Paper.Frontier.DuetShortAcross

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

/-- The same physical dye is present in the pre- and post-strike
segments. Nothing requires the machine to be intact in between. -/
theorem twoBanks : TwoBanks := by
  intro g j o y t z v r birth cap hit cost floor span past endAt
  rcases postStrike birth cap hit cost with earlier|⟨a,w,d,late,opened,berth,sheet⟩
  · exact .inl earlier
  have endW : w ≤ t := le_self_add.trans berth.le
  have start : a+j.s.high < w :=
    (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _).trans_lt opened
  have high := le_self_add.trans start.le
  have after : z ≤ w := le_self_add.trans (late.trans high)
  have vz : v ≤ z := (le_self_add.trans past.le).trans (le_self_add.trans endAt.le)
  let b := r+31980*j.s.high
  have stop : b+20*j.s.high ≤ z := by
    apply le_trans _ endAt.le
    unfold b
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bw : b ≤ w := le_self_add.trans (stop.trans after)
  refine .inr ⟨w,d,berth,?_,?_,fun i site => (sheet i site).2⟩
  · intro k dest
    obtain ⟨i,site,safe,fwd,rev⟩ := shortBridge (g:=g) j o y k dest
    have flow := throughColumn sheet start i site (endW.trans span)
      (sideColumn birth hit floor endW i site (.inr safe))
    obtain ⟨old,own,tint⟩ := bridgeEnd sheet start i site flow
      (past.trans_le (show r ≤ b from le_self_add)) bw
    rw [←tint]
    exact shortAcross birth hit floor span stop (bw.trans endW) past le_rfl k dest i site fwd rev own old
  intro i site
  have last := endW.trans (span.trans (add_le_add_left
    (vz.trans (show z ≤ z+20*j.s.high from le_self_add)) _))
  have afterFloor : 2*j.s.high ≤ z+20*j.s.high := floor.trans (vz.trans le_self_add)
  have lateRow := paidBirth birth hit (a:=z+20*j.s.high) le_rfl
    (span.trans (add_le_add_left (vz.trans le_self_add) _))
  exact throughColumn sheet start i site last
    ((lateRow.short endW).check i site _ (by simp))

#print axioms twoBanks

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

