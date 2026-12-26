module

public import Gacs.Paper.Time19.PressureSettled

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

variable {s : Level} {i : Input (Control.S s)} {r : Bool} {L : ℕ}
  {a b : Sprout s} {d : D s}

theorem readout (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ) :
    d.ends = endsStep i ∧ d.core.val.age = ageOut i ∧ d.core.val.size = sizeStep i (ageOut i) ∧
      d.core.val.dominant = dominantStep i := by
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have keep : change i = proceed i d.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  obtain ⟨r,eq⟩ := step.on live.1
  have fixed : continuing i (change i) := ⟨alive,step.kind ▸ live⟩
  rw [eq,Shift.putEnds,put_core]
  exact ⟨ite_eq_left fixed,by rw [keep];rfl,by rw [keep];rfl,by rw [keep];rfl⟩

theorem advance (old : i.center.2.kind = .germ) :
    (ageOut i).val ≤ i.center.2.core.val.age.val + 1 := by
  rw [ageOut,ite_eq_right (fun u => Kind.noConfusion (old.symm.trans u.1))]
  simp only [movement,marchStep]
  split
  · rename_i h
    exact (Thirteen.plus_age (x:=(cells i).center) h.2.2.1).1.le
  exact Nat.le_succ _

theorem writeSize (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ)
    (lower : i.center.2.core.val.age.val + 1 < threshold i.center.2)
    (upper : threshold i.center.2 ≤ d.core.val.age.val + 1) :
    d.core.val.size = report i.center.2.ends := by
  obtain ⟨-,age,size,-⟩ := readout step old on
  have limit := advance (i:=i) old
  rw [age] at upper
  rw [size]
  exact ite_eq_left ⟨old,show (ageOut i).val = i.center.2.core.val.age.val + 1 by omega,
    show (ageOut i).val + 1 = threshold i.center.2 by omega⟩
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
