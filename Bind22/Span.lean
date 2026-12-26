module

public import Aperture22.Result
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

/-! The damage bound of 12 bodies leaves at most 18 pitches between and including the first and the last hit one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

theorem scar_span (span : HitTwelve) {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) {k l : ℕ}
    (hk : e.scar k) (hl : e.scar l) : l ≤ k+17 := by
  obtain ⟨u,t,A,L⟩ := hk
  obtain ⟨z,w,D,R⟩ := hl
  have close := span e A D
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  by_contra! far
  have gap : (k:ℤ)*j.s.B+18*j.s.B ≤ (l:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [abs_lt] at close
  simp only [Ten.in_I,ite_true,Nineteen.place] at L R
  omega
end
end Gacs.Paper.Frontier.GTargets

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

def RimNever : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ∀ s t, v+45490*j.s.high ≤ s → t ≤ v+60000000*j.s.high → ¬j.RimLate e.y s t
end
end Gacs.Paper.Frontier.GTargets
