module

public import Gacs.Paper.Time19.PressureEffortOne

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

theorem effortBirth (seed : Seeded) (ok : Ordered e c b) (st : stands e c i b)
    (core : stands e c k q) (mid : k.val = center e.j.s)
    (was : (col e.j c i.val q).kind = .latent) (hist : Step e (body e.j c i.val) q b)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val b)) :
    ∃ j, stands e c j q ∧ effort e c j q + 2 ≤ effort e c i b := by
  have before := hist.lt.le
  have absent : ¬stands e c i q := fun h => Kind.noConfusion (h.on.symm.trans was)
  have more := ok.added seed before st absent
  let v := atCol e.j c i.val q
  rcases act.germ was st.on with fresh|⟨r,z,terms,src,pos,copy⟩
  · have loc : i = k := Subtype.ext
      (st.addr.symm.trans ((congrArg (fun x => x.addr.val) fresh).trans mid.symm))
    exact (absent (loc.symm ▸ core)).elim
  let j := (v.side r).2.core.val.addr
  have label : (col e.j c i.val b).core.val.addr = z := congrArg (fun x => x.addr) copy
  have place : j.val = i.val+sign r := by rw [←st.addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atJ := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
  change col e.j c j.val q = (v.side r).2 at atJ
  have germ : (col e.j c j.val q).kind = .germ := by rw [atJ];exact src
  have off : i.val ≠ center e.j.s := fun h => absent ((Subtype.ext (h.trans mid.symm) : i = k).symm ▸ core)
  have old : stands e c j q := hist.source st ⟨germ,by
    change (col e.j c j.val q).core.val.addr.val = j.val
    rw [atJ]⟩ place off
  have oldAge : datedAge e c i b = datedAge e c j q := by
    unfold datedAge
    rw [atJ]
    exact congrArg (fun x => x.age.val) copy
  have rel : i.val = j.val + sign (!r) := by rw [place,reverse_sign];ring
  have close := orderingOutside seed ok before mid core old st absent rel
  have dist := close.drift st
  refine ⟨j,old,?_⟩
  unfold effort
  simp only [show p₁ = 132 by rfl,show linkPrice = 66 by rfl]
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
