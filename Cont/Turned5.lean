module

public import Cont.Turned4

/-! **The record of a converting row on a real stage**, fifth part: a converted member is young.

`finish_count`: a Finish leaves a full counter of March. `Row.young`: the clause `young` of the record (`Ties.young`): a
position which held the arm cell at most three upper dwells and one date ago, and was filled since, holds a member at age 0. The
member has changed at most three times since its conversion, and needs 131 calls to its first March. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- A Finish leaves a full counter of March. -/
theorem finish_count {s : Level} {w : Ten.Input (Control.S s)} {d : Control.D s} (call : Follows w d)
    (old : w.center.2.kind.live) (live : d.kind.live) (e : ending w) : d.marchWait = loaded p₁ := by
  obtain ⟨v,rfl⟩ := call.on live.1
  rw [put_march]
  have c : (change w).kind.live := by
    have := call.kind
    rwa [this] at live
  have go : Control.continuing w (change w) := ⟨old,c⟩
  change (if Control.continuing w (change w) then if ending w then loaded p₁ else marchClock w else _) = _
  rw [ite_eq_left go,ite_eq_left e]

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i c : ℕ} {t u w : Time} {D : Bool}

namespace Row
variable (R : Row j z a N D) (V : Sight j z a N D)
include R V

end Row
end
end Gacs.Paper.SteadyBirth
