module

public import Gacs.Paper.Time19.PressureFirstGrow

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

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem sameActive (seed : Seeded) (ok : Ordered e c b) (left : stands e c i b)
    (right : stands e c k b) (enters : almost (col e.j c i.val b).core.val)
    (growing : gGrowing (col e.j c k.val b).core.val) :
    (col e.j c i.val b).core.val.size = (col e.j c k.val b).core.val.size ∧
      (col e.j c i.val b).core.val.dominant = (col e.j c k.val b).core.val.dominant := by
  obtain ⟨z,mid,core,body,bit⟩ := firstGrow seed g e c b ok i left enters
  have width : sizeAt e c z b = sizeAt e c i b := congrArg Stamp.width body
  have gate : (stamp (col e.j c k.val b).core.val).gate ≤ datedAge e c k b+1 := by
    have now : stamp (col e.j c k.val b).core.val = rawStamp (col e.j c k.val b).core.val :=
      ite_eq_right growing.2.ne
    rw [now]
    exact (right.ready seed ok.clear ok.cap le_rfl).beyond growing
  refine ⟨Fin.ext (width.symm.trans (right.sameFront seed ok mid gate).symm),bit.trans ?_⟩
  have mature : (stamp (col e.j c z.val b).core.val).start + drift e.j.s k < datedAge e c z b := by
    obtain ⟨p,place,_,after,before⟩ := centerAge seed ok.cap ok.clear (ok.paired _ le_rfl) left
    obtain rfl : p = z := Subtype.ext (place.trans mid.symm)
    have good := left.ready seed ok.clear ok.cap le_rfl
    obtain ⟨fresh,far⟩ := enters.span (huge g) good.2.2.1 (header seed g e c b ok i left)
    have last : (col e.j c p.val b).core.val.stageEnd.val =
        (col e.j c i.val b).core.val.stageEnd.val := congrArg Stamp.limit body
    have span : datedAge e c p b < (col e.j c p.val b).core.val.stageEnd.val := by
      rw [last]
      exact (before.trans (Nat.add_le_add_left ((ok.bound seed place left).trans_eq width) _)).trans_lt far
    have now : stamp (col e.j c p.val b).core.val = rawStamp (col e.j c p.val b).core.val :=
      ite_eq_right span.ne
    rw [now,body]
    exact (Nat.add_le_add_left ((ok.bound seed place right).trans_eq width) _).trans_lt
      (fresh.trans_le after)
  exact (flagNow seed ok mid core right mature).symm

theorem newGrowth {s : Level} {x : Cell s} (young : x.age.val < s.U-1)
    (old : ¬gGrowing x) (on : gGrowing (plus x)) : almost x := by
  have age := (Thirteen.plus_age young).1
  unfold gGrowing at on old
  rw [age] at on
  change x.stageStart.val + s.plan.R * x.size.val / 10 ≤ x.age.val + 1 ∧
    x.age.val + 1 < x.stageEnd.val at on
  exact ⟨on.2,by omega⟩

theorem prospective (seed : Seeded) (ok : Ordered e c b) (left : stands e c i b)
    (right : stands e c k b) (young : (col e.j c i.val b).core.val.age.val < e.j.s.U-1)
    (old : gAgree (col e.j c i.val b).core.val (col e.j c k.val b).core.val) :
    gAgree (plus (col e.j c i.val b).core.val) (col e.j c k.val b).core.val := by
  intro _ _ now active
  by_cases prev : gGrowing (col e.j c i.val b).core.val
  · exact old left.on right.on prev active
  exact sameActive seed ok left right (newGrowth young prev now) active

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
