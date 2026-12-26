module

public import Gacs.Paper.Frontier.CurtainPriorGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}


/-- Any violation in the settling dwells would be a post-capture
impact. That impact also violates the guard at capture itself. -/
theorem settling : SeedGoal := by
  intro D δ j e i a cap eq uv mid dry k near t dt
  rcases le_total e.u t with after|before
  · exact dry k near t ⟨after,dt.2⟩
  have on : k < j.s.Q := Nat.lt_of_succ_lt (Stage.around.inner mid near).2
  have back := eq.ge.trans (add_le_add_left dt.1 (2*j.s.high))
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have close : |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    have spatial := side
    rw [Ten.in_I] at spatial
    simp only [ite_true,show j.M.B=j.s.B from rfl] at spatial
    rw [abs_eq_max_neg]
    omega
  have active : Ten.active j.s.next.high e.a w := by
    refine ⟨e.early w ?_,high.trans ((add_le_add_left dt.2 _).trans e.stop)⟩
    exact back.trans_lt ((add_lt_add_left low (2*j.s.high)).trans_eq (by ring))
  have injury : Twenty.smudge j.s j.L j.h e.y e.a w :=
    ⟨z,test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,active,hit⟩
  have late := (e.recent_hit cap back low injury).1
  exact dry k near e.u ⟨le_rfl,uv⟩ e.u le_rfl le_self_add w
    ⟨late.trans_le le_self_add,high.trans (add_le_add_left before _)⟩ ⟨z,side,hit⟩

#print axioms settling
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

