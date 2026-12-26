module

public import Renewal21.Last
public import Renewal21.Read
public import Gacs.Paper.Frontier.RainGlassIncoming

/-! §20.3. Exclude Renewed at the actual new reading. Pass precisely
the remaining histories through the existing RestrictedLateRest caller. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {a t v u w : Time}


theorem renewed_exclusion : RenewedExclusion := by
  intro g j init _ e old
  obtain ⟨a,u,dry,lead,uv,first,ban,ready⟩ := old
  have anchor : j.DryAnchor e.x a u e.v :=
    ⟨dry,by simpa only [clockDate,Nat.cast_ofNat] using lead,uv,first,ban,e.cap.2.1⟩
  obtain ⟨w,wv,recent,stamp,dates,last,present⟩ := last_occupied anchor ready
  obtain ⟨l,lv,empty⟩ := e.old
  have av : e.a < e.v := le_self_add.trans_lt e.late
  obtain ⟨t,before,tv⟩ := exists_between (max_lt (max_lt lv av) wv)
  have lt := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt before
  have at₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt before
  have wt := (le_max_right _ _).trans_lt before
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have pos : 0 < (Nineteen.lookback j.s:Time) := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have cover := Twenty.read_prior j.r j.h safe e.openAt at₀.le
    (tv.le.trans e.soon) t le_rfl (lt_add_of_pos_right _ pos)
  have read := Stage.read_recent (j:=j) stamp dates last recent wt.le tv cover.1 cover.2
  have same := read.symm.trans (empty t lt tv)
  exact ((congrArg j.U.L.present same).mp present) j.U.L.vacancy.empty

theorem restore_restricted : RenewalRest → RestrictedLateRest := by
  intro rest g j init seen e other wet
  exact rest g j init seen e other wet (renewed_exclusion g j init seen e)

theorem renewal : RenewalGoal := ⟨renewed_exclusion,restore_restricted⟩

#check renewed_exclusion
#check restore_restricted
#print axioms Stage.Doom.stays_without_conversion
#print axioms Stage.Doom.cannot_retire
#print axioms renewed_rows
#print axioms last_occupied
#print axioms renewed_exclusion
#print axioms restore_restricted
#print axioms renewal

end
end Gacs.Paper.Frontier.Cradle.Glass
