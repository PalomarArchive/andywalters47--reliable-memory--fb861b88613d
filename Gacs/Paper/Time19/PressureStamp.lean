module

public import Gacs.Paper.Time19.PressureCommonGoal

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
variable {x : Cell s}

theorem Stamp.width_roll (z : Stamp) (R a : ℕ) : (z.roll R a).width = z.width := by
  unfold Stamp.roll
  split <;> rfl

theorem stampWidth (x : Cell s) : (stamp x).width = x.size.val :=
  Stamp.width_roll _ _ _

theorem stampUpdate (on : x.kind = .germ) : stamp x = rawStamp (stageUpdate x) := by
  by_cases eq : x.age.val = x.stageEnd.val
  · rw [stageUpdate,ite_eq_left ⟨on,eq⟩]
    exact ite_eq_left eq
  rw [stageUpdate,ite_eq_right (fun h => eq h.2)]
  exact ite_eq_right eq

theorem stampValid (v : validStage x) (paid : 0 < x.size.val) (big : 400000000 ≤ s.plan.R) :
    x.age.val < (stamp x).limit ∧ (x.age.val+2 = (stamp x).gate ↔
      x.age.val+2 = (rawStamp x).gate) := by
  have f := Nat.le_mul_of_pos_right s.plan.R paid
  unfold validStage at v
  by_cases eq : x.age.val = x.stageEnd.val
  · have next : stamp x = ⟨x.age.val,x.age.val+s.plan.R*x.size.val,x.size.val⟩ := ite_eq_left eq
    rw [next];simp only [Stamp.gate,rawStamp];omega
  have same : stamp x = rawStamp x := ite_eq_right eq
  rw [same];exact ⟨lt_of_le_of_ne v.2.2 eq,Iff.rfl⟩

theorem stampOut (act : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ) :
    rawStamp d.core.val = (stamp i.center.2.core.val).changed d.core.val.size.val := by
  obtain ⟨-,first,last⟩ := captured act old on
  rw [stampUpdate old,rawStamp,first,last]
  rfl

theorem Stamp.changed_self (z : Stamp) : z.changed z.width = z := rfl

theorem stampStill (act : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ)
    (lo : i.center.2.core.val.age.val < (stamp i.center.2.core.val).limit)
    (same : d.core.val.age.val = i.center.2.core.val.age.val) :
    stamp d.core.val = stamp i.center.2.core.val := by
  have read := readout act old on
  have stay : d.core.val.size = i.center.2.core.val.size := by
    rw [read.2.2.1]
    apply ite_eq_right
    rintro ⟨_,moved,_⟩
    rw [read.2.1] at same
    exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (same.symm.trans moved)
  rw [stamp,stampOut act old on,stay,←stampWidth,Stamp.changed_self,same,
    Stamp.roll,ite_eq_right lo.ne]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
