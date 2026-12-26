module

public import Gacs.Paper.Frontier.DuetLinked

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

/-- Even when the prior reading overhangs the left edge of the active
test, a hit near the start of this work period rules out a separate one
anywhere in the paid reach of the previous decoder. -/
theorem Linked.dry {w z : Time} (link : Linked e w z) (wet : e.Struck) (init : j.startBirth)
    (s : Six.Schedule (completed e).window) (strike : ¬NotEarly e s) :
    j.clearBand e.x (leadIn j.s w) (e.u-18*j.s.high) := by
  have born := Duet.lag e init (backArc g e wet init s strike)
  have big : 18*j.s.high ≤ e.u :=
    (mul_le_mul_of_nonneg_right
      (show (18:Time) ≤ 1200*j.s.Q by exact_mod_cast
        (show 18 ≤ 1200*j.s.Q by have := (stages j.s).1;omega)) zero_le).trans born.le
  unfold NotEarly at strike
  push Not at strike
  obtain ⟨t,⟨later,y,hit⟩,limit⟩ := strike
  change hitAt j.s j.L j.h e.x e.a false y t at hit
  change e.u < t at later
  have up : t ≤ e.u+2*j.s.next.high+3*j.s.high :=
    limit.trans (add_le_add_left (((s.compute 0).right.hi.le.trans s.above.date.2).trans
      (e.event.2.2.2.trans (add_le_add_left (Twenty.first j.r j.h e.event).1 _))) _)
  obtain ⟨W,island,hold⟩ := wet.hit.2
  have member := hold y t hit
  intro x near q reach stop bad
  have endAt : q+15*j.s.high ≤ e.u := by
    have budget := tsub_add_cancel_of_le big
    rify at budget stop ⊢;linarith only [budget,stop]
  have dist : |y-x| < Ten.grip (j.s.next.B:ℤ) := by
    unfold Ten.grip
    have place := Ten.in_I.mp hit.1
    simp only [Bool.false_eq_true,ite_false] at place
    unfold Stage.reach at near
    rw [abs_lt]
    omega
  have room := Nineteen.anchor_room j.s (room_of_width _ (Assembly.receiver.room g))
  have nearTime : t < q + 5*j.s.next.high := by
    have lead : w ≤ leadIn j.s w + 3*j.s.high := le_tsub_add
    have one : 1 ≤ j.s.high := by
      unfold Level.high
      exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from (scales_pos j.s.plan.large j.s.n).2.2)
    have small := link.lag
    rify at lead reach small up one room ⊢
    linarith only [lead,reach,small,up,one,room]
  have order := (le_self_add.trans endAt).trans_lt later
  have touched : Ten.link (Eleven.size j.s.plan.large (j.s.n+1))
      (Ten.point y t) (Ten.point x q) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y x ∧
      Ten.within (5*(j.s.next.high:ℝ)) (-(t:ℝ)) (-(q:ℝ))
    refine ⟨by rw [abs_lt] at dist; unfold Restore.near;omega,?_⟩
    rify at order nearTime
    constructor <;> linarith only [order,nearTime]
  have same := (Ten.far_iff _ _ _).mp island.2.2 _ member _
    ((Ten.damage_iff ..).mpr bad) touched
  have close := (Ten.close_bounds (Ten.island_close island member same)).2.2
  change -(q:ℝ) - -(t:ℝ) < 15*(j.s.high:ℝ) at close
  rify at endAt later
  linarith only [endAt,later,close]


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

