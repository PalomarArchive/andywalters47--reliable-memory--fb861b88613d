module

public import Gacs.Paper.S17.WholeReset
public import Gacs.Paper.S17.ClearRead

/-! §20.2. Centering the short guard at the actual pair of switch dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) 

theorem centered : Twenty.guarded j.r j.h e.y e.a false ∧
    Twenty.paired j.r j.h e.y e.a e.u e.v := by
  rw [e.same]
  exact ⟨e.watched.1,e.event⟩

end Stage.Closed

end
end Gacs.Paper.Frontier
