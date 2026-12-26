module

public import Gacs.Paper.S17.ShoulderTerm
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
public import Finish.Opening

/-! §17.2 → §20.2. Lower duration only requires service for the selected incident. -/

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
variable (e : j.RecoveryWindow)

/-- A late strike inherits genuinely clear fields on every
sufficiently interior undamaged old pitch. -/
theorem Incident.standby {e : j.RecoveryWindow} (q : e.Incident i v a b)
    (late : e.u+800000000020*j.s.high ≤ v) (on : recessed j.s 44 k)
    (good : t ∈ Set.Icc a b) : j.standby e.y k t :=
  e.pre_reset q.land q.prefixRow late on good

/-- Before and across the scar the measured pitch itself is enough.
The incident premise is used only after sixty million upper dwells. -/
theorem costed_incident (f : funded j.s)
    (back : ∀ {w r s}, w+60000000*j.s.high < t → e.Incident i w r s → e.lit w)
    (c : Core j.s i) (first : e.Opening)
    (origin : a+2*j.s.high = e.u)
    (shield : j.cleanStrip e.y i 1000000000 a e.v)
    (date : t ∈ Set.Icc e.u e.v)
    (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w) (still : Shift.back = 0 := by rfl) :
    e.costed i t := by
  by_cases hit : ∃ v, e.impact v ∧ v ≤ t+3*j.s.high
  · obtain ⟨v,q,seen⟩ := hit
    obtain ⟨r,u,land,ut⟩ := e.patch_start f c first date early q seen
    rcases lt_or_ge (v+60000000*j.s.high) t with late|soon
    · exact e.costed_full c (e.after_incident (back late) first f c origin shield q land late date.2 early still)
    have rt : r ≤ t := (le_self_add.trans land.near.le).trans ut
    have reach := land.survives f c origin shield ⟨ut,date.2⟩ soon early t ⟨rt,le_rfl⟩
    exact ⟨reach.1.shrink (by decide),reach.2,fun _ => ⟨v,q,seen,soon⟩⟩
  exact e.costed_full c (e.dry_end f c first date early hit)

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
