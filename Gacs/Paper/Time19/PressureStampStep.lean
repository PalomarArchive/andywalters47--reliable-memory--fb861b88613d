module

public import Gacs.Paper.Time19.PressureStamp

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
variable {f : ℕ → ℕ}

def alignedStamp (f : ℕ → ℕ) (x : Cell s) :=
  stamp x = Stamp.series s.plan.R f x.age.val

theorem stampStep (act : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ)
    (big : 400000000 ≤ s.plan.R) (valid : validStage i.center.2.core.val)
    (live : 0 < i.center.2.core.val.size.val) (past : alignedStamp f i.center.2.core.val)
    (pay : i.center.2.core.val.age.val + 2 = threshold i.center.2 →
       f i.center.2.core.val.age.val = (report i.center.2.ends).val) :
    alignedStamp f d.core.val := by
  obtain ⟨lo,gate⟩ := stampValid valid live big
  obtain ⟨-,age,size,-⟩ := readout act old on
  unfold alignedStamp at past ⊢
  have after := advances (i:=i) old
  have upper := advance (i:=i) old
  rw [←age] at after upper
  rcases after.eq_or_lt with same|later
  · rw [stampStill act old on lo same.symm,←same,past]
  have moved : d.core.val.age.val = i.center.2.core.val.age.val + 1 := by omega
  have jump := (congrArg Fin.val age.symm).trans moved
  rw [moved,Stamp.series,←past,Stamp.later,stamp,stampOut act old on,moved]
  by_cases due : i.center.2.core.val.age.val + 2 = threshold i.center.2
  · have now := writeSize act old on (by omega) (by omega)
    rw [ite_eq_left (gate.mpr due),now,pay due]
  have fixed : d.core.val.size = i.center.2.core.val.size := by
    rw [size]
    apply ite_eq_right
    rintro ⟨_,_,stamp⟩
    change (ageOut i).val+1 = threshold i.center.2 at stamp
    rw [jump] at stamp
    exact due stamp
  rw [ite_eq_right (fun h => due (gate.mp h)),fixed,←stampWidth,Stamp.changed_self]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
