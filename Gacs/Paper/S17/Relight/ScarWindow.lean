module

public import Gacs.Paper.S17.Relight.ScarExhaust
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

/-! §17.2. The remaining physical proof only has to treat recurrent local disturbances. All places and dates lie on the same history. No template for what the damage changed is assumed. -/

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



/-- Every two consecutive upper dwells in the first reading interval
encounter a local obstruction. Different observations can have different
causes, even on one strike. -/
def recurring (e : j.RecoveryWindow) (v : Time) :=
  ∀ r, v+20*j.s.high ≤ r → r+2*j.s.high ≤ v+109*j.s.high →
    ∃ t ∈ Set.Ico r (r+2*j.s.high), e.Obstruction t


/-- Quantify over just the incidents that reach the second
stage of the recovery argument. Both old surviving flanks
and the narrow interval come from the incident, not from a
separate construction chosen for the proof. -/
structure Remaining (e : j.RecoveryWindow) (i : ℕ) (v a b : Time)
    (r : Rims j.s) : Prop extends e.Urgent i v a b where
  hitSite : ∃ k < j.s.Q, e.scar k
  flanks : e.Flanks a v r

theorem Urgent.reduced (q : e.Urgent i v a b) (f : funded j.s)
    (hit : ∃ k < j.s.Q, e.scar k) :
    e.lit v ∨ ∃ r, e.Remaining i v a b r := by
  obtain ⟨r,both⟩ := q.bothFlanks f hit
  exact Or.inr ⟨r,q,hit,both⟩
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
