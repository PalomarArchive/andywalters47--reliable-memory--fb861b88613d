module

public import Dry21.Occupied
public import Dry21.Retention
public import Gacs.Paper.Gap15.Handover

/-! §20.3. A genuine new occupied reading has a vacant left interval.
The last dry capture gives a contradictory occupied observation
strictly inside that interval. This removes exactly DryOld from LateRest. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand.Cycle Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem dry_exclusion : DryExclusion := by
  intro g j init _ e old
  obtain ⟨a,_,span,dry,held⟩ := old
  have room := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  obtain ⟨u,w,pair⟩ := j.dry_pair room fund dry span held
  have present := dry_occupied pair
  obtain ⟨l,lv,empty⟩ := e.old
  have av : e.a < e.v := le_self_add.trans_lt e.late
  obtain ⟨t,before,tv⟩ := exists_between (max_lt (max_lt lv av) pair.strict)
  have lt := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt before
  have at₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt before
  have wt := (le_max_right _ _).trans_lt before
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover room init)
  have pos : 0 < (Nineteen.lookback j.s:Time) := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have cover := Twenty.read_prior j.r j.h safe e.openAt at₀.le
    (tv.le.trans e.soon) t le_rfl (lt_add_of_pos_right _ pos)
  have same := (pair.read span wt.le tv cover.1 cover.2).symm.trans (empty t lt tv)
  exact ((congrArg j.U.L.present same).mp present) j.U.L.vacancy.empty

theorem restore_late : RestrictedLateRest → LateRest := by
  intro rest g j init seen e other
  obtain ⟨d,m,ink⟩ := (rest g j init seen (e.first init) other (dry_exclusion g j init seen (e.first init))).letters
  have eq := e.hit.2.2.2.trans ink.word
  unfold Newborn.Impression
  rw [eq]
  rfl

theorem dry_old : DryOldGoal := ⟨dry_exclusion,restore_late⟩

#print axioms dry_occupied
#print axioms dry_exclusion
#print axioms restore_late
#print axioms dry_old

end
end Gacs.Paper.Frontier.Cradle.Glass
