module

public import Gacs.Paper.Frontier.DuetArcGoal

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

/-- At least one end's nine-percent search cannot meet any site
of the same 15B strike. -/
theorem farEnd (s : Level) (o y : ℤ) :
    ∃ i < s.Q, ∀ z, 100*|z-Nineteen.place s o i| ≤ 9*(s.next.B:ℤ) →
      ¬ |y-z| < 12*(s.B:ℤ) := by
  have bottom : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have size : 210 ≤ s.Q := (stages s).1
  have width : 210*(s.B:ℤ) ≤ (s.next.B:ℤ) := by
    rw [(limits s).1]
    exact_mod_cast Nat.mul_le_mul_right s.B size
  have endAt : Nineteen.place s o (s.Q-1) = o+(s.next.B:ℤ)-s.B := by
    rw [Nineteen.place, Nat.cast_sub (by omega), (limits s).1,Nat.cast_mul,Nat.cast_one]
    ring
  by_contra! fail
  obtain ⟨l,left,near⟩ := fail 0 (by omega)
  obtain ⟨r,right,close⟩ := fail (s.Q-1) (by omega)
  simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] at left
  rw [endAt] at right
  rw [abs_lt] at near close
  have L := le_trans (mul_le_mul_of_nonneg_left (le_abs_self (l-o)) (by decide : (0:ℤ) ≤ 100)) left
  have R := le_trans (mul_le_mul_of_nonneg_left (neg_le_abs (r-(o+s.next.B-s.B)))
    (by decide : (0:ℤ) ≤ 100)) right
  omega

theorem arcInside (e : j.Task) (reach : e.u ≤ v+reachSpan j.s)
    (edge : v ≤ e.u) (endAt : t ≤ v+3*j.s.high) (limit : v < t+attribSpan j.s) :
    Ten.active j.s.next.high e.a t := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Gap15.affordable room))
  have extra : reachSpan j.s ≤ j.s.next.high :=
    le_self_add.trans ((inside_full j.s).trans cost)
  have early := (Twenty.first j.r j.h e.event).1
  constructor
  · have pay : attribSpan j.s + reachSpan j.s ≤ 2*j.s.next.high := by
      rw [two_mul]
      exact add_le_add cost extra
    refine lt_of_lt_of_le ((early.trans reach).trans_lt (add_lt_add_left limit _)) ?_
    rw [add_assoc]
    exact add_le_add_right pay _
  exact endAt.trans ((add_le_add_left (edge.trans e.event.2.2.1.1.le) _).trans
    (completed e).window.stop)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

