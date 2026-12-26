module

public import Gacs.Paper.Time19.PressureEarlierProbe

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

theorem donorFlag (seed : Seeded) (endAt : t ≤ e.stop) (clear : steady e c t)
    (live : stands e c i t) (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (was : (col e.j c i.val q).kind = .latent) (hist : Step e (body e.j c i.val) q t) (off : i.val ≠ center e.j.s) :
    ∃ k r, closer e c i k r t ∧ stands e c k q ∧ flag e c i t = flag e c k q := by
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

  unfold flag
  rw [atK]
  exact congrArg (fun z => z.dominant) copy

theorem direction {s : Level} {x : Cell s} (face : outward x (!r)) :
    decide (x.addr.val < center s) = r := by
  cases r
  · change center s < x.addr.val at face
    exact decide_eq_false (not_lt.mpr face.le)
  · exact decide_eq_true face

theorem parentFlag (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) (close : closer e c i k r b) (prior : earlierPair e c i k r b) (older : ⌊q⌋₊ < ⌊b⌋₊)
    (hist : Step e (body e.j c i.val) q b) (prev : (col e.j c i.val q).kind ≠ .vac)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val b)) :
    stands e c k q ∧ flag e c i b = flag e c k q := by
  have early := hist.lt.le
  rcases previousKind act prev st.on with old|born
  · have was : stands e c i q := hist.stood st ⟨old,
      (congrArg Subtype.val (captured act old st.on).1).symm.trans st.addr⟩
    have link := close.back seed clear cap st early was
    have parent := link.2.2.1
    have pos : (col e.j c i.val q).core.val.addr.val ≠ center e.j.s :=
      was.addr.trans_ne (st.offAt close)
    obtain ⟨read,see⟩ := was.next parent (clear i q early was).1 (early.trans cap) link.2.1
    refine ⟨parent,(readout act old st.on).2.2.2.trans ?_⟩
    let a := atCol e.j c i.val q
    have kind : a.center.2.sprout.kind = .germ := old
    have off : a.center.2.sprout.addr.val ≠ center e.j.s := pos
    have way : decide (a.center.2.sprout.addr.val < center e.j.s) = r := direction link.1
    change dominantStep a = _
    have sib : (a.adjacent r ∧ (a.side r).2.kind = .germ ∧
        (a.side r).2.sprout.addr.val = a.center.2.sprout.addr.val + sign r) ∧
        layer (a.side r).2.sprout.toCell a.center.2.sprout.toCell := by
      refine ⟨⟨see link.2.2.2,?_,?_⟩,?_⟩
      · rw [read]; exact parent.on
      · change (a.side r).2.core.val.addr.val = (col e.j c i.val q).core.val.addr.val + sign r
        rw [read,parent.addr,was.addr,link.2.1]
      · change layer (a.side r).2.core.val (col e.j c i.val q).core.val
        rw [read]; exact prior q older early was link
    rw [dominantStep,ite_eq_right (not_not.mpr kind),ite_eq_right off,way]
    dsimp only
    rw [ite_eq_left sib]
    exact congrArg (fun z => z.core.val.dominant) read
  obtain ⟨k',r',d,src,copy⟩ := donorFlag seed cap clear st act born hist (st.offAt close)
  obtain ⟨rfl,rfl⟩ := close.forced d
  exact ⟨src,copy⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
