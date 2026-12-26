module

public import Gacs.Paper.Frontier.HueCarryGoal
public import Gacs.Paper.Frontier.Dye

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t q : Time} {k : ℕ}

abbrev level (r : Rise p δ) : Stage p δ :=
  ⟨r.m,r.n+1,r.w,r.localInput.init,r.localInput.next⟩

abbrev inner (r : Rise p δ) (x : ℤ) := |x-r.x| ≤ 198 * Lift21.big p.plan r.n
abbrev byStart (r : Rise p δ) (t : Time) := t ≤ SelfOrg.start p.plan (r.n+1)

theorem clean (r : Rise p δ) (inside : inner r x) (date : byStart r t) :
    Fourteen.guard (level r).M (level r).h x t true := by
  have room : |x-r.x| ≤ 5400*Lift21.big p.plan r.n :=
    inside.trans (by unfold Lift21.big; omega)
  exact Reach.paidGuard (j:=level r) (paid r room date) x (by simp) _ le_rfl

/-- No adjacent advertiser can explain a change of hue on
an uninterrupted stretch of occupation at an early date. -/
theorem noChange (r : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R)
    (init : (level r).startBirth) (inside : inner r x) (date : byStart r t)
    (old : (level r).present x q) (now : (level r).present x t) (qt : q ≤ t)
    (step : Follows ((level r).inputAt x q) ((level r).data x t)) :
    (level r).hue ((level r).h x t) = (level r).hue ((level r).h x q) := by
  let j := level r
  have sil : Hushed (j.inputAt x q) := by
    intro b adj
    by_cases alive : ((j.inputAt x q).side b).2.kind.live
    · obtain ⟨on,eq⟩ := Stage.nearby adj
      rw [eq] at alive ⊢
      have near : |Ten.shift x b j.M.B-x| ≤ Lift21.big p.plan r.n := by
        change _ ≤ (j.M.B:ℤ)
        cases b <;> simp [Ten.shift]
      have dist : |Ten.shift x b j.M.B-r.x| ≤ 2400*Lift21.big p.plan r.n := by
        refine (abs_sub_le _ x _).trans ((add_le_add near inside).trans ?_)
        unfold Lift21.big
        omega
      exact (quiet r big init _ dist q (qt.trans date) on alive).2.2.2 _
    rw [step.clean b alive]
    rfl
  have active : Quiet (j.inputAt x q).center.2 3000 :=
    quiet r big init x (inside.trans (by unfold Lift21.big; omega)) q (qt.trans date) old
  exact (updateQuiet big le_rfl active ((p.present _ _).mp old) step
    ((p.present _ _).mp now) sil).2

end FirstHue

end
end Gacs.Paper.Frontier
