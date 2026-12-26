module

public import Gacs.Paper.Time19.PressureSameWidth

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

theorem wishRadius (step : Follows i d) (on : d.kind = .germ) (good : proper i.center.2)
    (offer : d.sprout.wish (!r) = .germ) :
    drift s d.core.val.addr < d.core.val.size.val := by
  have wants := step.germWants on (!r) offer
  have growth := wants.2.1
  have ok := (readout step wants.1 on).2.2.1
  rw [(captured step wants.1 on).1,ok,keepSize (good.beyond growth)]
  have distance : |i.center.2.core.val.addr.val-center s| < (i.center.2.core.val.size.val:ℤ) :=
    wants.2.2.2.2.2.2.2.2.1
  have live := good.2.2.1
  unfold drift
  omega

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem birthReach (seed : Seeded) (endAt : t ≤ e.stop) (clear : steady e c t)
    (live : stands e c i t) (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (was : (col e.j c i.val q).kind = .latent) (hist : Step e (body e.j c i.val) q t) :
    (i.val = center e.j.s ∧ datedAge e c i t = 0) ∨
      (i.val ≠ center e.j.s ∧ ∃ k, stands e c k q ∧
        drift e.j.s i ≤ (col e.j c k.val q).core.val.size.val ∧
        datedAge e c i t = datedAge e c k q) := by
  have before := hist.lt.le
  let v := atCol e.j c i.val q
  rcases read.germ was live.on with fresh|⟨r,z,terms,src,pos,copy⟩
  · have h : (col e.j c i.val t).core.val.addr.val = center e.j.s :=
      congrArg (fun x => x.addr.val) fresh
    exact .inl ⟨live.addr.symm.trans h,congrArg (fun x => x.age.val) fresh⟩
  let k := (v.side r).2.core.val.addr
  have label : (col e.j c i.val t).core.val.addr = z := congrArg (fun x => x.addr) copy
  have place : k.val = i.val+sign r := by rw [←live.addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atK := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
  change col e.j c k.val q = (v.side r).2 at atK
  have germ : (col e.j c k.val q).kind = .germ := by rw [atK];exact src
  have was' : markedAt e (body e.j c k.val) k.val q := ⟨germ,by
    change (col e.j c k.val q).core.val.addr.val = k.val
    rw [atK]⟩
  have bid : (col e.j c k.val q).sprout.wish (!r) = .germ := by rw [atK];exact terms.1.2.2
  have off := wokenOff seed endAt (clear i t le_rfl live).1 before place was' bid
  have old := hist.source live was' place off
  have space := (clear k q before old).1
  obtain ⟨u,_,lag,_,step⟩ := priorHere (seed g e.j) (nearGuard space) (before.trans endAt)
    (by change (col e.j c k.val q).kind.live;rw [germ];decide)
  have early := (le_self_add.trans lag).trans before
  have prev := strictStage seed g e _ (nearGuard space) u (early.trans endAt) (step.germWants germ (!r) bid).1
  have low := wishRadius step germ prev bid
  change drift e.j.s (col e.j c k.val q).core.val.addr < (col e.j c k.val q).core.val.size.val at low
  rw [show (col e.j c k.val q).core.val.addr = k from Subtype.ext old.addr] at low
  refine .inr ⟨off,k,old,(driftStep place).trans low,?_⟩
  unfold datedAge
  rw [atK]
  exact congrArg (fun z => z.age.val) copy

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
