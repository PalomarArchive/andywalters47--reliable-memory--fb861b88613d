module

public import Gacs.Paper.Time19.PressureNextAgree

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

theorem stands.earlyAge (st : stands e c i b) (seed : Seeded) (ok : Ordered e c b) :
    (col e.j c i.val b).core.val.age.val < e.j.s.U-1 := by
  have low := beforeCompute g e (seed g e.j) (room1024 e) _ (ok.clear i b le_rfl st).1 b ok.cap st.on
  have := stages e.j.s
  unfold col;omega

theorem nextYoung (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (live : ((atCol e.j c i.val b).side r).2.kind.live) :
    ((atCol e.j c i.val b).side r).2.core.val.age.val < e.j.s.U-1 := by
  let y := body e.j c i.val
  change ((sight e.j y b).side r).2.core.val.age.val < _
  change ((sight e.j y b).side r).2.kind.live at live
  rcases actualSide e.j y b r with blank|⟨z,side,real,eq⟩
  · rw [blank] at live
    exact (live.1 rfl).elim
  rw [eq]
  have budget : below e.j.s e.stop := earlyStop g e (seed g e.j) (room1024 e)
  have low := localAge (seed g e.j) e.waiting.1 ((ok.cap.trans e.time).trans le_self_add)
    (budget.back ok.cap) (nextInside e.j (ok.clear i b le_rfl st).1 side).belt real
  have := stages e.j.s
  omega

theorem visibleBrother (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (see : (atCol e.j c i.val b).adjacent r = true)
    (sibs : siblings (col e.j c i.val b).core.val
      ((atCol e.j c i.val b).side r).2.core.val r) :
    ∃ k, stands e c k b ∧ ((atCol e.j c i.val b).side r).2 = col e.j c k.val b ∧
      sameWork (col e.j c i.val b).core.val (col e.j c k.val b).core.val r := by
  have germ : ((atCol e.j c i.val b).side r).2.kind = .germ :=
    visibleGerms seed g e _ (ok.clear i b le_rfl st).1 _ ok.cap _ sibs.2.1
  rcases sibs.2.2.1 with old|cross
  · let k := ((atCol e.j c i.val b).side r).2.core.val.addr
    have atK := sameRootSide see (old.2.1.trans (congrArg (·+sign r) st.addr))
    change col e.j c k.val b = _ at atK
    have was : markedAt e (body e.j c k.val) k.val b := by
      change (col e.j c k.val b).kind = .germ ∧ (col e.j c k.val b).core.val.addr.val = _
      rw [atK];exact ⟨germ,rfl⟩
    have age : (col e.j c k.val b).core.val.age.val ≤ (col e.j c i.val b).core.val.age.val + 1 := by
      rw [atK]
      have link := old.1
      unfold Thirteen.common Thirteen.ahead Thirteen.layer at link
      omega
    refine ⟨k,st.brother was (old.2.1.trans (congrArg (·+sign r) st.addr)) age,atK.symm,?_⟩
    rw [atK];exact old
  rcases cross.crossing with ⟨_,_,wrong⟩|⟨_,_,wrong⟩
  · exact ((nextYoung seed ok st (r:=r) sibs.2.1).ne wrong).elim
  exact ((st.earlyAge seed ok).ne wrong).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
