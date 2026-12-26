module

public import Gacs.Paper.S17.ApertureAim
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. A real right donor would already have crossed the still missing target. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi

/-- No interior member can occur to the right of a hole
before it is filled. The rightmost grant would use a lip out
of range, and a grant from the left already fills the hole. -/
theorem StripOn.no_right (f : funded j.s)
    (wall : rightLip j x r a b) (way : r.rightward = true)
    (left : r.L ≤ i) (right : i < k) (absent : ¬member j.A (Seventeen.baseAt j.A x i) t)
    (start : a ≤ u) (prior : u ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) u) : False := by
  obtain ⟨d,chain⟩ := chain_exists f g.inspect g.current g.young g.empty
    start (prior.trans stop) live
  cases d
  · apply no_return (u:=u) f wall way (by omega) (prior.trans stop)
    exact chain _ (by simp;omega)
  obtain ⟨w,past,birth⟩ := chain i (by simp;omega)
  exact absent (priorPair.paid (k:=i) (.inl ⟨w,past.trans prior,birth⟩)
    f g.inspect g.current (by have := g.R; omega) stop).1
end Chain
end Stage

end
end Gacs.Paper.Frontier
