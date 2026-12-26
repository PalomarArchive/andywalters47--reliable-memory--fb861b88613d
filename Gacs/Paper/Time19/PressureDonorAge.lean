module

public import Gacs.Paper.Time19.PressureSwitchView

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
theorem donorAge (seed : Seeded) (endAt : t ≤ e.stop) (clear : steady e c t)
    (live : stands e c i t) (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (was : (col e.j c i.val q).kind = .latent) (hist : Step e (body e.j c i.val) q t) (off : i.val ≠ center e.j.s) :
    ∃ k r, closer e c i k r t ∧ stands e c k q ∧ datedAge e c i t = datedAge e c k q := by
  have before := hist.lt.le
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
  have own := clear.stay seed endAt old before le_rfl
  refine ⟨k,r,⟨?_,place,own,?_⟩,old,?_⟩
  · obtain ⟨_,_,_,_,step⟩ := priorHere (seed g e.j) (nearGuard space) (before.trans endAt)
      (by change (col e.j c k.val q).kind.live;rw [germ];decide)
    apply inwardStep step germ (r:=r)
    · change (col e.j c k.val q).sprout.wish (!r) = .germ
      rw [atK];exact terms.1.2.2
    change (col e.j c k.val q).core.val.addr.val = _
    rw [old.addr,live.addr,place]
  · rw [←colorStable seed g e c t endAt clear k q old before,atK]
    exact congrArg (fun x => x.color) copy

  unfold datedAge
  rw [atK]
  have age := congrArg (fun z => z.age.val) copy
  exact age

theorem stands.offAt (st : stands e c i t) (h : closer e c i k r t) : i.val ≠ center e.j.s := by
  have face := h.1
  unfold outward at face
  rw [st.addr] at face
  have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
  split at face <;> omega

theorem closer.forced {k' : Address e.j.s} {r' : Bool}
    (h : closer e c i k r t) (d : closer e c i k' r' t) : k' = k ∧ r' = r := by
  obtain rfl := sameDirection d.1 h.1
  exact ⟨Subtype.ext (d.2.1.trans h.2.1.symm),rfl⟩

theorem closer.back (h : closer e c i k r b) (seed : Seeded) (clear : steady e c b)
    (cap : b ≤ e.stop) (now : stands e c i b) (earlier : q ≤ b) (was : stands e c i q) :
    closer e c i k r q := by
  obtain ⟨k',r',d⟩ := lineage seed g e c q (earlier.trans cap) (clear.earlier earlier) i was (now.offAt h)
  obtain ⟨rfl,rfl⟩ := h.forced (d.carry seed earlier cap clear was now)
  exact d

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
