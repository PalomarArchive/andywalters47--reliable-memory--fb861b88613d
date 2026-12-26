module

public import Mine.WideInput
public import Mine.LipFinal
public import Mine.SeamClosed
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

/-! The clock input holds at every width, so a wide strike needs only the traces input at every width. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Gap15 Seventeen Fifteen
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

theorem long_clocks_all : LongClocksAll := by
  intro g j init e req i v a b r rem tip dark r' shape l hr n idx calm row k kl kr joined
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have gap := seam_gap Stage.rim_bound g j init e rem r' shape l hr n idx calm k kl kr
  have lone := calm.lone rem paid shape (by omega) (by omega) idx row kl kr joined dark
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r') v (by omega) (by omega) idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have hi := long_split (j:=j) (u:=slot j v n) (rem.wide_opening shape.cover)
    (r'.middle (by omega) (by omega))
  have as : a ≤ purged j.A (slot j v n)+349*j.s.high :=
    le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans (start.trans (le_self_add.trans le_self_add)))))
  by_contra none
  have bad : ∀ s, purged j.A (slot j v n)+349*j.s.high ≤ s → s+3590*j.s.high ≤ j.observeAt (slot j v n) r' →
      ¬(28 < (plate j e.y s (r'.L-1)).age.on ∧ 28 < (plate j e.y s r'.R).age.on) := fun s lo hi lips =>
    none ⟨s,lo,hi,.inl lips,gap _ ⟨le_self_add.trans (lo.trans le_self_add),
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi⟩⟩
  have lips := bad _ le_rfl hi
  refine q.no_young_lip shape.cover l hr kl kr (lone.shorter le_rfl hi le_self_add) as
    (hi.trans (clip.trans last)) (fun n o t y => calm.outside n o t ⟨y.1,y.2.trans (hi.trans clip)⟩)
    (by omega) (gap _ ⟨le_self_add,le_self_add.trans hi⟩) (gap _ ⟨le_self_add.trans le_self_add,?_⟩)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi

/-- A wide strike follows from the other two inputs once the traces input drops its width limit. -/
theorem wide_of_traces (one : TracesAll) (three : NearTipL) : WideStrike :=
  wide_of_three one long_clocks_all three

/-- relight's exact statement from two inputs. -/
theorem actual_of_traces (one : TracesAll) (three : NearTipL) : actualOn ‹_› :=
  actual_of_wide_three one long_clocks_all three
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.wide_of_traces
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_traces
