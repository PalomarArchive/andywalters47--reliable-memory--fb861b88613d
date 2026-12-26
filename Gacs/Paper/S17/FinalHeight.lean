module

public import Finish.Axis
public import Gacs.Paper.S17.FinalMiss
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

/-! §17.2. Lift the disputed contact to one of two ordinary signed height orders. -/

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


/-- The ordinary representative is permitted throughout the disputed row. -/
def axis {s : Level} (z : Cell s) := Seventeen.height z z.age.on

theorem represents_self {s : Level} (z : Cell s) : representsOn z z.age.on := by
  simp [representsOn]

namespace Duel
variable (q : Duel j x k a b)
include q

/-- No gap of absolute height less than three can persist. -/
theorem separate (date : t ∈ Set.Icc a b) :
    let f := plate j x t
    axis (f k) + 3 ≤ axis (f (k+1)) ∨ axis (f (k+1)) + 3 ≤ axis (f k) := by
  let f := plate j x t
  have h := q.ready _ date
  have neigh := neighbours h
  have unequal : ¬ (axis (f k) = axis (f (k+1))+1 ∨
      axis (f (k+1)) = axis (f k)+1) :=
    fun t => q.apart _ date (adjacentOn h (represents_self _) (represents_self _) t)
  dsimp only
  simp only [axis,Seventeen.height,f] at unequal ⊢
  omega

/-- Age steps translate into height steps of size at most two. -/
theorem placed (n : ℕ) (on : n < j.s.Q) (date : t ∈ Set.Icc a b) :
    axis (plate j x t n) =
      2*↑(plate j x t n).age.on+|(n:ℤ)-center j.s| := by
  rw [axis,Seventeen.height,centerDist,q.pos _ date _ on]

end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
