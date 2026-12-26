module

public import Gacs.Paper.Frontier.HueBudget
public import Gacs.Paper.Frontier.HueRoot
public import Gacs.Paper.Frontier.Pigment
public import Gacs.Paper.S17.FirstBid
public import Gacs.Paper.S17.Lock

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
/-- The only remaining early colour sources are actual vacancies
filled before date0, or physical isolated creations after it. -/
def LocalInk {p : Design} {δ : ℝ} (r : Rise p δ) :=
  let j : Stage p δ := ⟨r.m,r.n+1,r.w,r.localInput.init,r.localInput.next⟩
  ∀ x, |x-r.x| ≤ 198 * Lift21.big p.plan r.n →
  ∀ t : Time, t ≤ SelfOrg.start p.plan (r.n+1) →
    Ten.birth j.M.L j.h x t →
    (t ≤ j.M.P.upper ∨ Ten.emerging j.M.L j.M.B j.h x j.M.P.lower t) →
    j.hue (j.h x t) = r.m.msg 0

def CarryGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Rise p δ),
    let j : Stage p δ := ⟨r.m,r.n+1,r.w,r.localInput.init,r.localInput.next⟩
    2*SelfOrg.cost ≤ p.plan.R → j.startBirth → j.startQuick → LocalInk r → HueClaim r

end FirstHue

end
end Gacs.Paper.Frontier
