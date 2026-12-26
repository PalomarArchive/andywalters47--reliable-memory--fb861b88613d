module

public import Gacs.Paper.S17.FinalPaid

/-! §17.2. Obtain full occupancy independently of the outstanding clock comparison. -/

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

/-- The deadline for each actual birth can be charged
without assuming the two grant fronts ever align their ages.
Thus the clock argument can use the whole completed row. -/
theorem swept_empty {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (later : v+45490*j.s.high ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u)) :
    Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
  have left := shape.L
  have right := shape.R
  have earlier : v ≤ u := le_self_add.trans later
  have frame := q.after_clear f init big shape later short last seen empty
  have g := frame.ready _ ⟨le_self_add.trans (after_rounds.trans le_self_add),le_rfl⟩ (frame.held f)
  refine q.ridge_front f (by omega) (by omega) shape.cover earlier last seen (frame.held f)
    ?_ (q.automatic_rivals f init big shape later short last seen empty)
  exact fun _ i r m => q.waiting_from_rear f init big (by omega) (by omega)
    shape.cover later last seen short g.current shape.rise
    (g.backed f (after_rounds.trans le_self_add)) i r m
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
