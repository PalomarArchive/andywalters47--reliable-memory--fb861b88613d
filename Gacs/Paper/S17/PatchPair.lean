module

public import Gacs.Paper.S17.PatchRecovery
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §20.2. The first threatened reading remains clear in the core. A missing full row is necessarily close to a real hit. -/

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

/-- The physical obligation along a chosen center line. -/
def costed (i : ℕ) (t : Time) :=
  j.StripOn e.y i Twelve.reach t ∧ (stateRow j.r j.h e.y t i).age.on < j.s.U-1 ∧
    (¬rowOn j.r j.h e.y t → ∃ v, e.impact v ∧ v ≤ t+3*j.s.high ∧
      t ≤ v+60000000*j.s.high)

theorem costed_full (c : Core j.s i) (row : j.fullReading e.y i t) : e.costed i t :=
  ⟨whole_stripOn (c.space.smaller (by decide)) row.1,row.2,
    fun bad => False.elim (bad row.1)⟩

/-- Before any late clock reading the two full-row branches are
unconditional up to the first hit, and follow from Relight after
recovery. Across the healing window the cone supplies all 43 sites. -/
theorem costed_pair (f : funded j.s) (back : e.Relight)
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
    · exact e.costed_full c (e.after_recovery back f c origin shield q land late date.2 early still)
    have rt : r ≤ t := (le_self_add.trans land.near.le).trans ut
    have reach := land.survives f c origin shield ⟨ut,date.2⟩ soon early t ⟨rt,le_rfl⟩
    exact ⟨reach.1.shrink (by decide),reach.2,fun _ => ⟨v,q,seen,soon⟩⟩
  exact e.costed_full c (e.dry_end f c first date early hit)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
