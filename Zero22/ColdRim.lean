module

public import Mine.TracesAge
public import Mine.NearFull
public import Gacs.Paper.S17.RidgeDeparture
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b t v : Time} {e : j.RecoveryWindow}

/-- An unbroken exterior run cannot hold a retirement order at an age
strictly above decision, even after a backward correction at zero.
No promise on the numerical age of the exterior is needed. -/
theorem Urgent.cold_rim (q : e.Urgent i v a b) (on : k < j.s.Q)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) a t)
    (time : t ≤ v+60000000*j.s.high) :
    ¬((stateRow j.r j.h e.y t k).doomed = true ∧
       j.s.U-2*j.s.Q < (stateRow j.r j.h e.y t k).age.val) := by
  rintro ⟨retire,high⟩
  refine q.run_dry on run time ⟨?_,?_⟩
  · exact (congrArg (fun c => c.doomed) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).trans retire
  have same : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val = (stateRow j.r j.h e.y t k).age.val :=
    congrArg (fun c => c.age.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))
  rw [same]
  exact high

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
