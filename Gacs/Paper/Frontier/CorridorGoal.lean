module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureBoundEnds

@[expose] public section

-- kept: only what the growth proof uses
/-! §§21.4, 21.11. The unexceptional colour of actual contacts over a short growth round. The caller can keep the very same initial hole for every round. -/
namespace Gacs.Paper.Frontier.Cradle.Corridor
open MeasureTheory Eleven Twelve Thirteen Fourteen SelfOrg Lift21
open Time19 Time19.Chase Time19.Chase.Pressure 
open scoped Control Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {p : Design} {δ : ℝ} {r : Stage p δ} {x y z l h : ℤ} {t u : Time}
variable {g : Goal} {e : Round g}

def room (r : Stage p δ) : ℤ := (2*(r.s.Q:ℤ)+7)*r.s.B

def Coverage : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ), r.startBirth →
    replenish (shown p.orbit) r.w r.n ∧ SelfOrg.move (shown p.orbit) r.w r.n

def InkGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {x y : ℤ} {t : Time},
    LocalInput r.trial p.orbit r.n x r.w →
    originColor (shown p.orbit) r.w r.n r.trial.msg y (start p.plan r.n) (room r) →
    2*SelfOrg.cost ≤ p.plan.R → r.startBirth →
    |y-x| ≤ 150*big p.plan r.n →
    t ≤ byFinish p.plan r.n → t ≤ start p.plan r.n+(r.s.Q:Time)*readSlice p.plan r.n →
    r.present y t → r.hue (r.h y t) = r.trial.msg 0

end
end Gacs.Paper.Frontier.Cradle.Corridor

