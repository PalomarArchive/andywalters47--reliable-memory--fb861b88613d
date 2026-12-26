module

public import Gacs.Paper.S17.BeamRead

/-! §16.4 → §20.2. A thawed member cannot move backward while within the work period. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Both sides of an ordinary March call remain inside the
period. There is no allowance for a backward rephasing here. -/
theorem cold_increase {i : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Control.Follows i z) (m : i.center.2.kind = .member) (n : z.kind = .member)
    (ice : (Control.cells i).center.frozen.val = 0)
    (early : (Control.cells i).center.age.val < s.U-1) :
    (Control.cells i).center.age.val ≤ z.repair.age.val := by
  rcases cold_price h m n ice with q|⟨eq,_⟩
  · exact (early.ne q.1).elim
  rw [←eq]
  change _ ≤ (march (Control.cells i) _).1.age.val
  unfold march
  split
  · rw [(plus_age early).1]
    exact Nat.le_succ _
  exact le_rfl

end Stage

end
end Gacs.Paper.Frontier
