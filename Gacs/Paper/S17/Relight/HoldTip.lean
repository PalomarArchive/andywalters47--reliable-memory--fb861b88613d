module

public import Gacs.Paper.S17.Relight.HoldGoal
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

/-! §17.2. At a true tip there is no outside member address for a correction. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}

open Control

/-- A tip cannot listen for a two-sided pulse. Its own age is
therefore bounded even if the cell just beyond the colony is corrupt. -/
theorem tipForward {c : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (read : Control.Follows c z)
    (old : c.center.2.kind = .member) (live : z.kind = .member)
    (out : outer j.s k) (idx : (cells c).center.addr.val = (k : ℤ)) :
    z.core.val.age.on ≤ c.center.2.core.val.age.on+1 := by
  apply forward_price (j:=j) read old live
  intro _ motion _
  obtain ⟨_,_,_,_,both,_⟩ := motion
  change (pulseRead c).center.toCell.addr.val = (k : ℤ) at idx
  rcases out with left|right
  · have lo := (both false).2.that.2.1
    have step := (both false).2.next
    simp only [sign,Bool.false_eq_true,↓reduceIte] at step
    omega
  have hi := (both true).2.that.2.2
  have step := (both true).2.next
  simp only [sign,↓reduceIte] at step
  omega
end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
