module

public import Gacs.Paper.Time19.PressureContribution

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

theorem heldEndpoint (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i q) (later : stands e c i t)
    (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (before : q < t) (endAt : t ≤ b) (prev : recorded e c q) (r : Bool) :
    further r (limitAt e c i q r) (limitAt e c i t r) := by
  rcases (prev i st r).1 with same|⟨k,u,pos,dt,prior,src,shade⟩
  · rw [same]
    exact later.extendsFrom (later.ready seed clear cap endAt) r
  have early := before.le.trans endAt
  have seen := clear.stay seed cap prior dt.le early
  have pass := fromNeighbor st later read seen pos (clear i q early st).1 (early.trans cap)
    (shade.trans (inkStays seed cap clear prior dt.le early))
  rw [pass,←src]
  exact (prev k seen r).2 u dt.le prior

theorem bornEnd (lat : (col e.j c i.val q).kind = .latent) (st : stands e c i t)
    (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (hist : Step e (body e.j c i.val) q t) (r : Bool) :
    limitAt e c i t r = i.val ∨ ∃ k : Address e.j.s, k.val = i.val + sign r ∧ stands e c k q ∧
      limitAt e c k q r = limitAt e c i t r ∧
      (col e.j c i.val t).core.val.color = (col e.j c k.val q).core.val.color := by
  rcases read.bornEnds lat st.on r with own|⟨see,germ,hue,pos,eq⟩
  · exact .inl ((congrArg Subtype.val own).trans st.addr)
  have place : ((atCol e.j c i.val q).side r).2.core.val.addr.val = i.val + sign r :=
    pos.trans (congrArg (·+sign r) st.addr)
  have here := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
  rcases hist.sourceOr (k:=((atCol e.j c i.val q).side r).2.core.val.addr) st (by
    change (col e.j c _ q).kind = .germ ∧ (col e.j c _ q).core.val.addr.val = _
    rw [here];exact ⟨germ,rfl⟩) place with src|own
  swap
  · exact .inl (own r)
  refine .inr ⟨((atCol e.j c i.val q).side r).2.core.val.addr,place,src,?_,?_⟩
  · unfold limitAt
    rw [here];exact (congrArg Subtype.val eq).symm
  rw [here];exact hue

theorem limitAt.eq (same : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) t) :
    limitAt e c i q r = limitAt e c i t r := by
  unfold limitAt col Stage.data
  rw [same]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
