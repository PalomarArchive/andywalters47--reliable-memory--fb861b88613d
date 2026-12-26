module

public import Gacs.Paper.Time19.PressureWidth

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

theorem captured (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ) :
    d.core.val.addr = i.center.2.core.val.addr ∧
    d.core.val.stageStart = (stageUpdate i.center.2.core.val).stageStart ∧
    d.core.val.stageEnd = (stageUpdate i.center.2.core.val).stageEnd := by
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have keep : change i = proceed i d.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  obtain ⟨r,eq⟩ := step.on live.1
  rw [eq,put_core,keep]
  exact ⟨rfl,rfl,rfl⟩

theorem followSpan (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ)
    (h : proper i.center.2) : tagSpan d.core.val := by
  obtain ⟨-,start,stop⟩ := captured step old on
  obtain ⟨-,age,size,-⟩ := readout step old on
  have prior := ((complete.mp h).2).positive
  have pos : 0 < d.core.val.size.val := by
    rw [size]
    unfold sizeStep
    dsimp only
    split
    · exact prior
    exact h.2.2.1
  have drift := advances (i:=i) old
  refine ⟨?_,?_,pos⟩
  · rw [start,stop,stageUpdate]
    split
    · exact le_self_add
    exact h.1
  rw [start,stop,stageUpdate]
  split
  · rename_i endAt
    have early := h.1
    have day := endAt.2
    have through : threshold i.center.2 ≤ i.center.2.core.val.age.val + 1 := by
      unfold threshold
      omega
    rw [size,keepSize (i:=i) through]
    exact fun _ => rfl
  intro young
  have past : i.center.2.core.val.age.val + 1 < threshold i.center.2 := by
    rw [age] at young
    exact (Nat.add_le_add_right drift _).trans_lt young
  rw [size]
  have stable : sizeStep i (ageOut i) = i.center.2.core.val.size := by
    unfold sizeStep
    dsimp only
    apply ite_eq_right
    rintro ⟨_,_,eq⟩
    rw [age] at young
    exact young.ne eq
  rw [stable]
  exact h.2.1 past

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
