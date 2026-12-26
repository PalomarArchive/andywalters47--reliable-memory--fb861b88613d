module

public import Gacs.Paper.S17.TipInjury
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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

/-! §17.2. Recover an ordinary period from the addressed conclusion, with one possible end exception. -/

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

/-- When the island lies in the body away from both ends,
the addressed conclusion of §17.2 is already a single ordinary
period. Otherwise the sole extra reading is the touched tip. -/
theorem Landing.one_period (q : e.Landing i v a b) (f : funded j.s) (c : Core j.s i)
    (length : v+60000000*j.s.high < e.v)
    (date : t ∈ Set.Icc b (v+60000000*j.s.high))
    (row : addressed j.A e.y t)
    (touched : ∀ k < j.s.Q, outer j.s k → e.tipInjury k →
      (stateRow j.r j.h e.y t k).age.on + j.s.Q/2+1 < j.s.U) :
    wholeOn j.r j.h e.y t := by
  refine ⟨row.1,single_by_endsOn (s:=j.s) row.1.1 (fun l h => (row.2 l h).2) ?_,?_⟩
  · intro k h out
    by_cases edge : e.tipInjury k
    · exact touched k h out edge
    have safe := e.safe_tip edge (q.starts.trans q.near.ge) length.le
    exact (q.tip f c h safe date).2.2
  intro k h
  exact ⟨(j.ground.letters _ (row.1.1.1 k h)).1,(row.2 k h).1⟩

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
