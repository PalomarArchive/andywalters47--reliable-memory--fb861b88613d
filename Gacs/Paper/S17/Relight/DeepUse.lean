module

public import Gacs.Paper.S17.Relight.DeepWings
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

/-! §17.2. Two independent sources of protection for the whole exterior. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q


/-- Well inside the row we can pay for every possible backward
adjustment. Near an end, the actual tip clock bounds the age.
Together these protect all the exterior against terminal retirement
and expedited Purge, including across a change of work period. -/
theorem deep_reserve (f : funded j.s) (shape : e.Deep r v)
    (on : flank (j:=j) r k) (at' : a ≤ t) (short : t ≤ v+60000000*j.s.high)
    (seen : e.exterior r a t)
    (dead : (stateRow j.r j.h e.y t k).doomed = true) :
    (stateRow j.r j.h e.y t k).age.val ≤ j.s.U-2*j.s.Q := by
  have stop := short.trans q.room.le
  by_cases still : Shift.back = 0
  case neg =>
    by_contra! old
    have here : b ∈ Set.Icc a b := ⟨le_self_add.trans q.land.near.le,le_rfl⟩
    rcases le_total t b with pre|later
    · rcases ((q.land.base t ⟨at',pre⟩).1.2.2 k on.1).1.2 with h|h
      · exact still h
      exact Bool.false_ne_true (h.2.symm.trans dead)
    have mark := (q.initial_doom shape.cover on later short seen dead old).1
    rcases ((q.land.base b here).1.2.2 k on.1).1.2 with h|h
    · exact still h
    exact Bool.false_ne_true (h.2.symm.trans mark)
  rw [←on_still still]
  by_cases inset : recessed j.s (90000033+64) k
  case neg =>
    have l := shape.left
    have h := shape.right
    have size := q.core.size
    unfold recessed at inset
    exact q.wing_margin f shape.cover ⟨at',stop⟩ short seen on.1 (by omega)
  rcases le_total t b with pre|later
  · have prior : (stateRow j.r j.h e.y t k).age.on + 5*j.s.Q < j.s.U :=
      q.initial_age ⟨at',pre⟩ on.1
    omega
  have order : e.u+(66*j.s.Q+46:Time)*j.s.high ≤ b := by
    apply le_of_add_le_add_right (a:=20*j.s.high)
    have h := shape.old.trans q.land.room
    rw [add_assoc,←add_mul,add_assoc,show (46:Time)+20=66 by norm_num]
    exact h
  have price := q.earlyFloor still order inset
  exact le_of_not_gt (fun old =>
    price.not_gt (q.initial_doom shape.cover on later short seen dead (by rwa [on_still still] at old)).2)

/-- On the actual first exterior loss the control table now
leaves only one branch. The two deep ends may be in distinct
periods during the interruption. -/
theorem hot (f : funded j.s) (shape : e.Deep r v)
    (short : t ≤ v+60000000*j.s.high) (loss : e.firstCharge r v a t) :
    e.hotFace r v a t := by
  obtain ⟨k,on,w,date,sw,dropped,_,u,ready,ext,act,why⟩ := loss
  have clock := q.deep_reserve f shape on (le_self_add.trans ready)
    (act.before.le.trans (date.2.trans short)) ext
  rcases why with ⟨done,terminal⟩|⟨dir,edge,dying,wait,kill|decay⟩
  · have v₀ := clock terminal
    have cut : (stateRow j.r j.h e.y u k).age.val = j.s.U-1 := done.1
    have len := stages j.s
    have num := decision_room j.s
    have sz := q.core.size
    omega
  · exact ((clock kill.1).not_gt kill.2.1).elim
  exact ⟨k,dir,edge,w,date,sw,dropped,u,ready,ext,act,dying,wait,decay⟩

end RecoveryWindow.Urgent
namespace RecoveryWindow

/-- Recovery without supplying any retirement or purge facts
about the flanks on the mature interior portion of §17.2. -/
theorem deep : DeepGoal := by
  intro p d j e i v a b u r q f init big shape low high calm held
  exact charge q f init big shape.toLane low high (fun c => calm (q.hot f shape high c)) held

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
