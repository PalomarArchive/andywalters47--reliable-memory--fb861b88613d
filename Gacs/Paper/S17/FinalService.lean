module

public import Gacs.Paper.S17.FinalExcess

/-! §17.2(4) → §20.2. Relighting after crossing an empty, late rising scar. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

open Chain
/-- A single observation of the physical heights 20 places
behind each possible meeting suffices. No ordering of the
updates, intervening pin or phase commitments, or final
resolved clock row is required. -/
theorem lit_of_spacing (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b)
    (held : e.planted r a (v+51458*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (v+51190*j.s.high))
    (spacing : let d := rounds j.A (purged j.A (v+45490*j.s.high)) r.length
      ∀ k, r.L ≤ k+1 → k < r.R →
      Duel j e.y k d (j.observeAt (v+45490*j.s.high) r) →
        let c := plate j e.y (d+2773*j.s.high)
        |axis (c (k-20))-axis (c (k+21))| ≤ 41) :
    e.lit v := by
  by_contra miss
  obtain ⟨k,lo,hi,open₀⟩ := q.final_duel f init big shape held empty miss
  exact open₀.sample.not_ge (spacing k lo hi open₀)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
