module

public import Gacs.Paper.Time19.PressureRecordedAll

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

theorem historyStep (seed : Seeded) (ok : Ordered e c t) (st : stands e c i t) :
    ∃ q, ⌊q⌋₊ < ⌊t⌋₊ ∧ q < t ∧ t < q+2*e.j.s.high ∧
      (col e.j c i.val q).kind ≠ .vac ∧ Follows (atCol e.j c i.val q) (col e.j c i.val t) ∧
      Step e (body e.j c i.val) q t := by
  obtain ⟨q,⟨z,sw,qz,zt⟩,qt,hist,cost,present,act,old⟩ := orderedRead seed ok.cap ok.clear st
  refine ⟨q,?_,qt,cost,((installed g).present _ _).mp present,act,hist⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (installed g).qread e.j.w e.j.n) sw
    rw [date] at qz zt
    exact lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr qz) (Nat.le_floor zt)

theorem birthOffer (seed : Seeded) (ok : Ordered e c t)
    (live : stands e c i t) (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (was : (col e.j c i.val q).kind = .latent) (hist : Step e (body e.j c i.val) q t) (off : i.val ≠ center e.j.s) :
    ∃ k r, closer e c i k r t ∧ stands e c k q ∧ datedAge e c i t = datedAge e c k q ∧
      (col e.j c k.val q).sprout.wish (!r) = .germ := by
  have before := hist.lt.le
  have clear := ok.clear
  have endAt := ok.cap
  let v := atCol e.j c i.val q
  rcases read.germ was live.on with fresh|⟨r,z,terms,src,pos,copy⟩
  · have h : (col e.j c i.val t).core.val.addr.val = center e.j.s :=
      congrArg (fun x => x.addr.val) fresh
    exact (off (live.addr.symm.trans h)).elim
  let k := (v.side r).2.core.val.addr
  have label : (col e.j c i.val t).core.val.addr = z := congrArg (fun x => x.addr) copy
  have place : k.val = i.val+sign r := by rw [←live.addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atK := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
  change col e.j c k.val q = (v.side r).2 at atK
  have germ : (col e.j c k.val q).kind = .germ := by rw [atK];exact src
  have old : stands e c k q := hist.source live ⟨germ,by
    change (col e.j c k.val q).core.val.addr.val = k.val
    rw [atK]⟩ place off
  have space := (clear k q before old).1
  obtain ⟨_,_,_,_,step⟩ := priorHere (seed g e.j) (nearGuard space) (before.trans endAt)
    (by change (col e.j c k.val q).kind.live;rw [germ];decide)
  have bid : (col e.j c k.val q).sprout.wish (!r) = .germ := by rw [atK];exact terms.1.2.2
  have faced : outward (col e.j c i.val t).core.val (!r) := by
    apply inwardStep step germ (r:=r) bid
    change (col e.j c k.val q).core.val.addr.val = _
    rw [old.addr,live.addr,place]
  have own := clear.stay seed endAt old before le_rfl
  refine ⟨k,r,⟨faced,place,own,?_⟩,old,?_,bid⟩
  · rw [←colorStable seed g e c t endAt clear k q old before,atK]
    exact congrArg (fun x => x.color) copy
  unfold datedAge
  rw [atK]
  exact congrArg (fun z => z.age.val) copy

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
