module

public import Gacs.Paper.Time19.PressureMature

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}
theorem earlierCount (step : Follows i d) (old : i.center.2.kind = .germ)
    (good : proper i.center.2) (before : beforeSize d) (phase : 2 ≤ agePhase d) :
    sameCount i.center.2 d ∧ agePhase d ≤ agePhase i.center.2 + 1 := by
  obtain ⟨addr,start,stop⟩ := captured step old before.1
  obtain ⟨_,age,size,_⟩ := readout step old before.1
  have shift := advance (i:=i) old
  have lo := advances (i:=i) old
  rw [←age] at shift lo
  have same : stageUpdate i.center.2.core.val = i.center.2.core.val := by
    apply ite_eq_right
    rintro ⟨_,last⟩
    have n := (Fourteen.duration _ old last).1
    unfold agePhase at phase
    rw [start,n,←last] at phase
    omega
  rw [same] at start stop
  have fixed : threshold d = threshold i.center.2 := by rw [threshold,start,stop];rfl
  have early := before.2
  rw [fixed] at early
  have past := (Nat.add_le_add_right lo 1).trans_lt early
  have retained : sizeStep i (ageOut i) = i.center.2.core.val.size := by
    unfold sizeStep
    dsimp only
    apply ite_eq_right
    rintro ⟨_,_,gate⟩
    rw [age] at early
    exact early.ne gate
  refine ⟨⟨⟨old,past⟩,fun h => past.not_ge (good.beyond h),
    addr.symm,(size.trans retained).symm,start.symm,stop.symm⟩,?_⟩
  unfold agePhase
  rw [start];omega

theorem predecessor : Predecessor := by
  intro seed g e y space q endAt early phase
  obtain ⟨u,h,delay,present,read,hist⟩ := previous (seed g e.j) space endAt early.1
  have same := hist.either
  have paid := (le_self_add.trans delay).trans endAt
  have old := (previousKind read (((installed g).present _ _).mp present) early.1).resolve_right
    (fun was => olderNotBorn seed space paid read was early phase)
  have ok := strictStage seed g e y (nearGuard space) u paid old
  obtain ⟨keep,cost⟩ := earlierCount read old ok early phase
  exact ⟨u,h,delay,read,keep,cost,same⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
