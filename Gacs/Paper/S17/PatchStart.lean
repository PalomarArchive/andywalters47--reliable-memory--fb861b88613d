module

public import Gacs.Paper.S17.PatchBase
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

/-! §16.4. Select an initial cone cross-section without assuming persistence at the damaged edge. -/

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

/-- Genuine pre-island rows. When the injury immediately
follows the capture, take the two settled dwells of that capture.
Otherwise stop twenty dwells before the exhibited injury. -/
structure Landing (i : ℕ) (d a b : Time) : Prop where
  near : a+2*j.s.high = b
  starts : e.u ≤ b
  drySide : b < d
  room : d ≤ b+20*j.s.high
  choice : b = e.u ∨ b+20*j.s.high = d
  base : ∀ w ∈ Set.Icc a b, rowOn j.r j.h e.y w ∧ j.belowAtOn e.y i w

theorem patch_start (f : funded j.s) (c : Core j.s i) (first : e.Opening)
    (date : t ∈ Set.Icc e.u e.v) (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w)
    (hit : e.impact v) (seen : v ≤ t+3*j.s.high) :
    ∃ a b, e.Landing i v a b ∧ b ≤ t := by
  obtain ⟨u,eq⟩ := e.window_start first
  rcases le_or_gt v (e.u+20*j.s.high) with recent|older
  · exact ⟨u,e.u,⟨eq,le_rfl,hit.1,recent,Or.inl rfl,
      fun _ h => e.initial_rows c first eq h⟩,date.1⟩
  let b := v-20*j.s.high
  have link : b+20*j.s.high = v :=
    tsub_add_cancel_of_le (le_add_self.trans older.le)
  have ub : e.u < b := lt_of_add_lt_add_right (older.trans_eq link.symm)
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have bt : b < t := by
    suffices b+20*j.s.high < t+20*j.s.high from lt_of_add_lt_add_right this
    exact (link.le.trans seen).trans_lt
      (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _)
  let a := b-2*j.s.high
  have two : a+2*j.s.high = b :=
    tsub_add_cancel_of_le ((two_settle.trans first.started).trans ub.le)
  have ua : u ≤ a := le_of_add_le_add_right (eq.le.trans (ub.le.trans two.ge))
  have clean := e.prior_impact hit eq.ge (bt.le.trans date.2) link.le
  have chain := e.first_below c first eq early
  have span : b < v := (lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_eq link
  refine ⟨a,b,⟨two,ub.le,span,link.ge,Or.inr link,?_⟩,bt.le⟩
  intro w h
  exact ⟨j.whole_untilOn f c.inner (e.first_warm first eq) clean
    (fun r g => chain r ⟨g.1,g.2.trans bt⟩) ⟨ua.trans h.1,h.2⟩,
    chain w ⟨ua.trans h.1,h.2.trans_lt bt⟩⟩

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
