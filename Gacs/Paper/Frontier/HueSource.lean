module

public import Gacs.Paper.Frontier.HueStrip

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t q : Time} {k : ℕ}

/-- One real parent generation. The source is read strictly before
the child appears. Its initial request consumed at least 16 dwells.
This argument needs only a past interval of the sender's life. -/
theorem parent (r : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R)
    (init : (level r).startBirth) (quick : (level r).startQuick)
    (inside : inner r y) (date : byStart r t) {b : Bool}
    (pos : y = Ten.shift x b (level r).M.B)
    (arm : Ten.byArm (level r).M.L (level r).M.Tr (level r).M.B
      (level r).h x (level r).M.P.lower t b) :
    let j := level r
    ∃ a, a + 16*j.s.low ≤ t ∧ Ten.birth j.M.L j.h y a ∧
      j.hue (j.h y a) = j.hue (j.h x t) := by
  let j := level r
  obtain ⟨z,left,bid⟩ := arm.1
  have stamp : leftValue j.h y t z := pos.symm ▸ left
  obtain ⟨q,qt,span⟩ := stamp
  obtain ⟨v,qv,vt⟩ := exists_between qt
  have eq := span v qv vt
  obtain ⟨ask,ink⟩ := j.bidRequest bid
  have on : j.present y v := by
    change j.M.L.present (j.h y v)
    rw [eq]
    exact bid.1.1
  obtain ⟨a,av,born,sw,run,color⟩ := episode r big init inside (vt.le.trans date) on
  have issued : (j.issuer.fields (j.h y v)).creating (!b) = true := by
    rw [eq]
    exact ask
  have load := (Reach.loaded init quick (clean r inside (av.trans (vt.le.trans date))) born).2 (!b)
  have paid := (Seventeen.born_debt j.issuer (!b) run av sw issued load).2
  refine ⟨a,paid.trans vt.le,born,?_⟩
  exact color.symm.trans ((congrArg j.hue eq).trans ink)

end FirstHue

end
end Gacs.Paper.Frontier
