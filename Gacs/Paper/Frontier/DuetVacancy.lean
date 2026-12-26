module

public import Gacs.Paper.Frontier.DuetAnchor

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

/-- A missing structural commitment is much stronger than
a rejected packet. It forces the previous grid value to be vacant. -/
theorem previousEmpty (fresh : ¬ Prior e) (after : 0 < e.u) :
    ∃ n : ℕ, (n:Time)+1 = e.u ∧
      ¬ j.U.L.present (decoded j.r j.h e.x n) ∧
      ∀ v ∈ Set.Ico (n:Time) e.u,
        decoded j.r j.h e.x v = decoded j.r j.h e.x n := by
  obtain ⟨d,date⟩ := grid_candidate j.r j.h e.x j.gridline e.before.1
  cases d with
  | zero => rw [date,Nat.cast_zero] at after;exact False.elim (lt_irrefl _ after)
  | succ n =>
    rw [Nat.cast_succ] at date
    refine ⟨n,date.symm,?_,?_⟩
    · intro live
      obtain ⟨k,last,⟨w,pick,_⟩,_⟩ := Nineteen.actual j.r j.h j.gridline live
      exact fresh ⟨n,k,w,date.symm,last,pick⟩
    intro v d
    have floor : ⌊v⌋₊ = n := (Nat.floor_eq_iff (zero_le : 0 ≤ v)).mpr ⟨d.1,d.2.trans_eq date⟩
    exact (decoded_grid j.r j.h j.gridline e.x v).trans (by rw [floor])

/-- This direct hit occurs inside the actual task window,
so the active upper test can be shifted to the birth anchor. -/
theorem earlyHit (s : Six.Schedule (completed e).window) (strike : ¬NotEarly e s) :
    ∃ t y, Twenty.hitAt j.s j.L j.h e.x e.a false y t ∧ e.u < t ∧ t ≤ e.a+2*j.s.next.high := by
  unfold NotEarly at strike
  push Not at strike
  obtain ⟨t,⟨later,y,hit⟩,limit⟩ := strike
  refine ⟨t,y,hit,later,?_⟩
  have room := room_of_width j.s (Assembly.receiver.room g)
  have space := gap j.s s.above.core.size room (show (0:Fin 3) < 1 by decide)
  have reach := Gate.distant s.above (s.compute 0).right (s.compute 1).left space
  have charge : s.cb 0+3*j.s.high < s.ca 1 :=
    lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 62000000) zero_le)) reach
  exact limit.trans (charge.le.trans ((s.compute 1).order.le.trans
    ((s.compute 1).right.hi.le.trans (s.above.date.2.trans e.event.2.2.2))))

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

