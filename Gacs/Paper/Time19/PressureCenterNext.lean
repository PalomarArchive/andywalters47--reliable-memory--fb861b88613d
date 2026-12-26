module

public import Gacs.Paper.Time19.PressureStageInterval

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

theorem nextCenterRead (ok : Ordered e c b) (st : stands e c i t)
    (start : switch e.j.h (body e.j c i.val) t)
    (go : ∃ w, t < w ∧ w ≤ b ∧ switch e.j.h (body e.j c i.val) w) :
    ∃ v ≤ b, Seven.nextSwitch e.j.h (body e.j c i.val) t v ∧
      ∃ q, t ≤ q ∧ q ≤ v ∧ col e.j c i.val q = col e.j c i.val t ∧
        Follows (atCol e.j c i.val q) (col e.j c i.val v) := by
  obtain ⟨w,after,wb,stamp⟩ := go
  let j := e.j
  let y := body j c i.val
  have tb := after.le.trans wb
  have space := (ok.clear i t tb st).1
  have on : j.present y t := ((installed g).present _ _).mpr
    (st.on.trans_ne (by decide : Kind.germ ≠ .vac))
  have safe := dayGuard e.waiting.1 space.inside (((tb.trans ok.cap).trans e.time).trans le_self_add)
  obtain ⟨v,next,_⟩ := nextAt (j:=j) on safe
  have vb := (next.2.2 w after stamp).trans wb
  have checked := dayGuard e.waiting.1 space.inside (((vb.trans ok.cap).trans e.time).trans le_self_add)
  obtain ⟨q,early,lag,_,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite start next on checked
  refine ⟨v,vb,next,q,early.le,le_self_add.trans lag,?_,j.physical _ _ _ act⟩
  change j.h y q = j.h y t at seen
  change (j.cell (j.h y q)).2 = (j.cell (j.h y t)).2
  rw [seen]

theorem beginRise (seed : Seeded) (ok : Ordered e c b) (mid : k.val = center e.j.s)
    (live : stands e c k t) (atStart : (phaseTag e c k t).start = datedAge e c k t)
    (first : (col e.j c k.val t).marchWait.val = p₁)
    (act : Follows (atCol e.j c k.val t) (col e.j c k.val b))
    (sw : switch e.j.h (body e.j c k.val) b) (early : t ≤ b) :
    Rise e c k b ∧ datedAge e c k b = datedAge e c k t := by
  let v := atCol e.j c k.val t
  have st := ok.clear.stay seed ok.cap live early le_rfl
  have old := live.on
  obtain ⟨age,count⟩ := marchData act old st.on
  have fresh : v.center.2.marchWait.val = p₁ := first
  have stay : (march (cells v) v.center.2.marchWait).1 = (cells v).center := by
    apply by_contradiction
    intro moved
    have impossible := ((Thirteen.moves _ _).mp moved).1
    rw [fresh] at impossible
    exact (by decide : ¬p₁ = 1) impossible
  rw [stay] at age
  have same : datedAge e c k b = datedAge e c k t := congrArg Fin.val age
  have rawEq := stampOut act old st.on
  have past := (live.phase seed (ok.before early)).2
  refine ⟨⟨st,mid,Fin.ext ?_,?_,?_,sw⟩,same⟩
  · have beginAt : (col e.j c k.val b).core.val.stageStart.val = (phaseTag e c k t).start :=
      congrArg Stamp.start rawEq
    exact same.trans (beginAt.trans atStart).symm
  · have last : (col e.j c k.val b).core.val.stageEnd.val = (phaseTag e c k t).limit :=
      congrArg Stamp.limit rawEq
    rw [same,last]
    exact past
  rw [count,marchRegular old (.inr (show Seventeen.pause < v.center.2.marchWait.val by rw [fresh];decide))]
  have earlier : ¬(0 < v.center.2.marchWait.val ∧ v.center.2.marchWait.val ≤ Seventeen.pause ∧
      ¬mayMarch (cells v)) := by rw [fresh];exact fun h => (by decide : ¬p₁ ≤ Seventeen.pause) h.2.1
  rw [Seventeen.resumed,ite_eq_right earlier]
  change (waitStep true (col e.j c k.val t).marchWait).2.val = _
  have restarted : (col e.j c k.val t).marchWait = loaded p₁ := Fin.ext first
  rw [restarted]
  decide

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
