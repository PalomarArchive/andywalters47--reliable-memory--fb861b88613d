module

public import Short22.WallBase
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

/-! Ages in a band at an end of the row, after dawn. If every member of the band is near a safe age during the
dwell before dawn, every member stays near one until dusk: a member either stood a dwell before, or was born
from a neighbour in the row, and within one dwell such births run in one direction only. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- The age A is at most n steps on the circle from an age more than 4Q below U. -/
def Safe (s : Level) (n A : ℕ) : Prop := ∃ base, base+4*s.Q < s.U ∧ round s.U n base A

theorem Safe.step {s : Level} {A B : ℕ} (h : Safe s n A) (hA : A < s.U) (hB : B < s.U) (r : round s.U m A B) :
    Safe s (n+m) B := by
  obtain ⟨base,hb,rr⟩ := h
  exact ⟨base,hb,rr.trans (by omega) hA hB r⟩

theorem Safe.mono {s : Level} {A : ℕ} (h : Safe s n A) (nm : n ≤ m) : Safe s m A := by
  obtain ⟨base,hb,rr⟩ := h
  exact ⟨base,hb,rr.mono nm⟩

theorem Safe.off {s : Level} {A : ℕ} (h : Safe s n A) (small : n < 2*s.Q) : A ≠ s.U-2*s.Q := by
  obtain ⟨base,hb,rr⟩ := h
  unfold round at rr
  omega
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
