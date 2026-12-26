module

public import Gacs.Paper.S17.PatchHit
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

/-! §16.4. Anchor the cone at a genuine full row before the island. -/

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

/-- In addition to a full ordinary row, the selected pitch still
excludes a reverse jump from zero through the last age. -/
def fullReading (j : Stage p d) (x : ℤ) (i : ℕ) (t : Time) :=
  rowOn j.r j.h x t ∧ (stateRow j.r j.h x t i).age.on < j.s.U-1

theorem continue_full (f : funded j.s) (c : Core j.s i)
    (warm : j.warmRowOn x a t) (safe : j.pitchGuard x a t)
    (length : a+2*j.s.high ≤ t) (before : ∀ w ∈ Set.Ico a t, j.belowAtOn x i w) :
    j.fullReading x i t := by
  have past : a+j.M.P.upper ≤ t := by
    change a+j.s.high ≤ t
    rw [two_mul] at length
    exact (add_le_add_right le_self_add _).trans length
  have row {w : Time} (d : w ∈ Set.Icc a t) := j.whole_untilOn f c.inner warm safe before d
  exact ⟨row ⟨le_self_add.trans past,le_rfl⟩,
    (j.whole_survivesOn c.inner (Nat.lt_of_succ_lt c.inner.2) past safe
      (fun w h => row ⟨h.1,h.2.le⟩) before).2⟩

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- A committed initial letter always supplies a real warm interval.
No member claim is used at negative time. -/
theorem window_start (first : e.Opening) :
    ∃ a : Time, a+2*j.s.high = e.u :=
  ⟨e.u-2*j.s.high,tsub_add_cancel_of_le (two_settle.trans first.started)⟩

theorem initial_rows (c : Core j.s i) (first : e.Opening)
    (eq : a+2*j.s.high = e.u) (date : t ∈ Set.Icc a e.u) :
    rowOn j.r j.h e.y t ∧ j.belowAtOn e.y i t := by
  have near := (eq.ge.trans (add_le_add_left date.1 _)).trans (add_le_add_right two_settle t)
  exact ⟨first.row t date.2 near,(first.young i c t date.2 near).below⟩

theorem first_below (c : Core j.s i) (first : e.Opening)
    (eq : a+2*j.s.high = e.u)
    (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w) :
    ∀ w ∈ Set.Ico a t, j.belowAtOn e.y i w := by
  intro w g
  rcases le_total w e.u with h|h
  · exact (e.initial_rows c first eq ⟨g.1,h⟩).2
  exact early w ⟨h,g.2⟩

theorem first_warm (first : e.Opening) (eq : a+2*j.s.high = e.u) :
    j.warmRowOn e.y a t := by
  intro w date short
  exact first.row w (short.le.trans eq.le)
    ((eq.ge.trans (add_le_add_left date.1 _)).trans (add_le_add_right two_settle w))

/-- A fully clear prefix, including its genuinely settled first
capture, remains a complete ordinary row until its first late age. -/
theorem dry_end (f : funded j.s) (c : Core j.s i) (first : e.Opening)
    (date : t ∈ Set.Icc e.u e.v) (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w)
    (none : ¬∃ w, e.impact w ∧ w ≤ t+3*j.s.high) :
    j.fullReading e.y i t := by
  obtain ⟨b,h⟩ := e.window_start first
  exact continue_full f c (e.first_warm first h)
    (e.impact_quiet first.quiet h.ge date.2 none) (h.le.trans date.1) (e.first_below c first h early)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
