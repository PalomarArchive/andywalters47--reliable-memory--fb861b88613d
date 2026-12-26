module

public import Gacs.Paper.Frontier.DuetPaired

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

theorem openPitch (e : j.Task) (s : Six.Schedule (completed e).window) :
    ∃ i : ℕ, j.s.Q/2 ≤ i ∧ i ≤ j.s.Q/2 + 400 ∧ Stage.inside j.s i 108 ∧
      ∀ k, Stage.around i 108 k → Fourteen.guard j.M j.h (Nineteen.place j.s e.x k) e.u true := by
  have huge := s.above.core.size
  obtain ⟨z,all⟩ := Curtain.cover (completed e).window
  let i := if z ≤ j.s.Q/2+108 then j.s.Q/2+400 else j.s.Q/2
  have mid : Stage.inside j.s i 108 := by unfold Stage.inside i;split <;> omega
  refine ⟨i,by unfold i;split <;> omega,by unfold i;split <;> omega,mid,?_⟩
  intro k near
  by_contra bad
  obtain ⟨l,h⟩ := all k ⟨(Stage.around.inner mid near).2.trans' (Nat.lt_succ_self k),
    e.u,⟨le_rfl,e.event.2.2.1.1.le⟩,bad⟩
  unfold Stage.around i at near
  split at near <;> omega

theorem shieldBack {w : Time} (e : j.Task)
    (dry : j.clearBand e.x (leadIn j.s w) (e.u-18*j.s.high))
    (on : i < j.s.Q) (clear : Fourteen.guard j.M j.h (Nineteen.place j.s e.x i) e.u true)
    (start : seedAt j.s w ≤ v) (finish : v ≤ e.u) :
    Fourteen.guard j.M j.h (Nineteen.place j.s e.x i) v true := by
  apply Fourteen.cover
  rintro t low high ⟨z,side,bad⟩
  change v < t+4*j.s.high at low
  change t ≤ v+3*j.s.high at high
  have span : |z-Nineteen.place j.s e.x i| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B = j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  have point : z ∈ Ten.I j.s.next.B e.x false :=
    test_band on (y:=Nineteen.place j.s e.x i) (by simp) span
  rcases le_or_gt t (e.u-18*j.s.high+3*j.s.high) with before|after
  · have coord := Ten.in_I.mp point
    simp only [Bool.false_eq_true,ite_false] at coord
    apply dry z (by unfold Stage.reach;omega) t _ before bad
    unfold seedAt at start
    rify at low start ⊢;linarith only [low,start]
  by_cases dt : t ≤ e.u
  · have fee : 18*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
      have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
      have b : Twelve.p₂ = 2838 := rfl
      rw [Fifteen.splitT,tau,p,b,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    apply e.before.1.2.1 z point t (dt.trans le_self_add) _ bad
    have l : e.u-18*j.s.high < t := lt_of_le_of_lt le_self_add after
    exact lt_of_le_of_lt le_tsub_add (add_lt_add_left l _ ) |>.trans_le (add_le_add_right fee _)
  exact clear e.u le_rfl le_self_add t
    ⟨(not_le.mp dt).trans_le le_self_add,high.trans (add_le_add_left finish _)⟩ ⟨z,side,bad⟩


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

