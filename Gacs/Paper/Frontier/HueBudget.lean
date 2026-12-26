module

public import Gacs.Paper.S11.Charged
public import Gacs.Paper.Frontier.HueCone

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000

theorem cap (f : Layout) (n : ℕ) :
    (start f (n+1):Time) < ((3000+1:ℕ):Time)*Eleven.lower f.R (n+1) := by
  have large : 529 ≤ hiFactor f.R n := by
    rw [(period_factors f.large n).2]
    exact le_trans (Nat.mul_le_mul f.large (f.large.trans (base_factors f.large n).1)) le_add_self
  have upper : 529 * Eleven.upper f.R n ≤ Eleven.upper f.R (n+1) := by
    rw [mul_comm 529]
    exact Nat.mul_le_mul_left _ large
  have ratio : 402 * Eleven.upper f.R (n+1) ≤ 403 * Eleven.lower f.R (n+1) := f.lock_cost (n+1)
  have h := (rise_bounds f n).2
  have p := (scales_pos f.large (n+1)).2.2
  rw [SelfOrg.start,rise_succ]
  have r : C₂ * (rise f n + Eleven.upper f.R (n+1)) < (3000+1)*Eleven.lower f.R (n+1) := by
    norm_num [C₂,Twelve.span₀]
    omega
  exact_mod_cast r

theorem paid {p : Design} {δ : ℝ} (r : Rise p δ) {y : ℤ} {t : Time}
    (dist : |y-r.x| ≤ 5400*Lift21.big p.plan r.n)
    (deadline : t ≤ start p.plan (r.n+1)) :
    SelfOrg.safe r.w (r.n+1) y 0 t (9*B p.plan.R (r.n+1)) := by
  intro z near u upper _ miss
  have small : 0 < (B p.plan.R (r.n+1):ℤ) := by
    exact_mod_cast (scales_pos p.plan.large (r.n+1)).1
  rw [abs_le] at dist near
  unfold Lift21.big at dist
  apply r.localInput.clean z _ _ u _ _ miss.1
  · change r.x-Lift21.guard*(B p.plan.R (r.n+1):ℤ) ≤ z
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · change z < r.x+(Lift21.guard+2:ℤ)*B p.plan.R (r.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact upper.trans (add_le_add_left deadline _)
  exact (show (Lift21.endDate p.plan r.n:Time) <
    Lift21.Ysize p.plan r.n*(Eleven.upper p.plan.R r.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan r.n).trans_le le_add_self

/-- All visible early upper records in the core satisfy the silent
germ or dormant alternative, even with arbitrary phases below. -/
theorem quiet : QuietGoal := by
  intro p δ r j big init y dist t deadline seen
  refine quietAt (j:=j) (k:= 3000) big init (by omega) ?_ (deadline.trans_lt (cap p.plan r.n)) seen
  intro z near
  have room : |z-r.x| ≤ 5400*Lift21.big p.plan r.n := by
    refine (abs_sub_le z y r.x).trans ((add_le_add near dist).trans ?_)
    change ((3000:ℕ):ℤ)*Lift21.big p.plan r.n + _ ≤ _
    norm_num
    omega
  exact Reach.paidGuard (j:=j) (paid r room deadline) z (by simp)

end FirstHue

end
end Gacs.Paper.Frontier
