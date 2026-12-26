module

public import Gacs.Paper.Frontier.DuetHeritageGoal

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

open scoped Control
/-- A source near the inspected endpoint cannot already be mature
during the first four dwells. Only the nearby portion of the history
is needed in this argument. -/
theorem youngAt {x y : ℤ} (e : j.Task) (init : j.startBirth)
    (sight : deepPast j.s j.L j.h x e.u) (small : e.u ≤ reachSpan j.s)
    (near : 25*|y-x| ≤ (j.s.next.B:ℤ)) (date : t ≤ e.u)
    (low : t ≤ 4*j.s.high) (alive : (j.data y t).kind.live) :
    (j.data y t).kind = .germ ∧ (j.data y t).core.val.age.val ≤ 6 := by
  have width : 210*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 210 ≤ j.s.Q from (stages j.s).1)
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have clear : FirstHue.cone j y 6 t := by
    intro z edge w when
    apply Fourteen.cover
    rintro r _ cost ⟨l,inside,bad⟩
    have dist : 100*|l-x| ≤ 9*(j.s.next.B:ℤ) := by
      change |z-y| ≤ ((6:ℕ):ℤ)*j.s.B at edge
      change l ∈ Ten.I j.s.B z true at inside
      have bound := Ten.in_I.mp inside
      simp only [ite_true] at bound
      rw [abs_le] at edge
      have before : 25*(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 25)).trans near
      have after : 25* -(y-x) ≤ (j.s.next.B:ℤ) :=
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 25)).trans near
      rcases le_total 0 (l-x) with b|b
      · rw [abs_of_nonneg b];omega
      rw [abs_of_nonpos b];omega
    have span : e.u < attribSpan j.s := lt_of_lt_of_le
      (lt_add_of_le_of_pos small (by positivity : 0 < 6*j.s.high)) (inside_full j.s)
    exact sight l dist r (cost.trans (add_le_add_left (when.trans date) _))
      (span.trans_le le_add_self) bad
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have funds := (Gap15.affordable room).cover
  unfold lossJ budgetJ at funds
  rw [show attribUnits = 846302829 by decide] at funds
  have n := (stages j.s).1
  have early : t < ((6+1:ℕ):Time)*j.s.low := by
    have rate := (limits j.s).2.2.2.2
    have wait := (limits j.s).2.2.1
    norm_num
    rw [← NNReal.coe_le_coe] at rate low
    rw [← NNReal.coe_lt_coe] at wait ⊢
    push_cast at rate low wait ⊢
    linarith only [low,rate,wait]
  have present : j.present y t := ((Assembly.receiver.design g).present _ _).mpr alive.1
  exact Cradle.Splice.young j init (by omega) clear early present alive


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

