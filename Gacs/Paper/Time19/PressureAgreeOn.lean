module

public import Gacs.Paper.Time19.PressureLineage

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

theorem sameDirection {s : Level} {x : Cell s} {r k : Bool} (a : outward x (!r))
    (d : outward x (!k)) : r = k := by
  cases r <;> cases k <;> simp [outward] at a d ⊢ <;> omega

theorem inwardAhead {s : Level} {x y : Cell s}
    (a : outward x (!r)) (place : y.addr.val = x.addr.val + sign r) :
    Thirteen.ahead y x := by
  rw [Thirteen.ahead,centerDist,centerDist,place,abs_lt]
  cases r
  · simp [sign,outward] at a ⊢
    rw [abs_of_pos (show 0 < x.addr.val-center s by omega)]
    omega
  simp [sign,outward] at a ⊢
  rw [abs_of_neg (show x.addr.val-center s < 0 by omega)]
  omega

theorem related (close : closer e c i k r q) (st : stands e c i q)
    (ok : ¬conflict e c i q) :
    siblings (col e.j c i.val q).core.val (col e.j c k.val q).core.val r := by
  let a := (col e.j c i.val q).core.val
  let d := (col e.j c k.val q).core.val
  have own : a.kind = .germ := st.on
  have other : d.kind = .germ := close.2.2.1.on
  have place : d.addr.val = a.addr.val + sign r := by
    unfold d a
    rw [close.2.2.1.addr,st.addr];exact close.2.1
  have time : Thirteen.layer d a := Classical.byContradiction fun bad =>
    ok ⟨k,r,close,.inl bad⟩
  refine ⟨by change a.kind.live;rw [own];decide,by change d.kind.live;rw [other];decide,
    .inl ⟨.inr ⟨inwardAhead close.1 place,time⟩,place,iff_of_true own other,?_,?_⟩,
    close.2.2.2,?_⟩
  · change growthLink a d r; simp [growthLink,own]
  · change growthLink d a (!r); simp [growthLink,other]
  intro _ _ first next
  exact ⟨Classical.byContradiction fun bad => ok ⟨k,r,close,.inr ⟨first,next,.inl bad⟩⟩,
    Classical.byContradiction fun bad => ok ⟨k,r,close,.inr ⟨first,next,.inr bad⟩⟩⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
