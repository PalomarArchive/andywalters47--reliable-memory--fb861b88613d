module

public import Gacs.Paper.Time19.PressureInk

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

def recorded (e : Round g) (c : ℤ) (t : Time) :=
  ∀ i : Address e.j.s, stands e c i t → ∀ r,
    provenance e c i t r ∧
    ∀ u ≤ t, stands e c i u → further r (limitAt e c i u r) (limitAt e c i t r)

theorem incoming (st : stands e c i q) (later : stands e c i t)
    (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (hist : Step e (body e.j c i.val) q t) (prev : recorded e c q) (r : Bool) : provenance e c i t r := by
  let v := atCol e.j c i.val q
  have write : limitAt e c i t r = (endsStep v r).val := by
    unfold limitAt
    rw [(readout read st.on later.on).1]
  unfold endsStep at write
  dsimp only at write
  split at write
  · rename_i h
    let k := (v.side r).2.core.val.addr
    have place : k.val = i.val+sign r := by rw [←st.addr]; exact h.2.2.2
    have eq := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) h.2.1 place
    change col e.j c k.val q = (v.side r).2 at eq
    have was : markedAt e (body e.j c k.val) k.val q := by
      change (col e.j c k.val q).kind = .germ ∧ (col e.j c k.val q).core.val.addr.val = _
      rw [eq];exact ⟨h.2.2.1,rfl⟩
    rcases hist.sourceOr later was place with src|own
    swap
    · exact .inl (own r)
    right
    have shade : ink e c i q = ink e c k q := by
      have same := touchInk (j:=e.j) (x:=body e.j c i.val) (t:=q) (i:=r) h.2.1
      have pos : Ten.shift (body e.j c i.val) r e.j.M.B = body e.j c k.val := by
        rw [place]; exact donorBody (j:=e.j) (c:=c) (i:=i.val) (r:=r)
      rw [pos] at same
      exact same (st.on.trans_ne (by decide)) (src.on.trans_ne (by decide))
    refine ⟨k,q,place,hist.lt,src,?_,(keepsInk read st.on later.on).symm.trans shade⟩
    rw [limitAt,eq];exact write.symm
  have same : limitAt e c i t r = limitAt e c i q r := write
  rcases (prev i st r).1 with own|⟨k,u,pos,dt,atU,src,shade⟩
  · exact .inl (same.trans own)
  exact .inr ⟨k,u,pos,dt.trans hist.lt,atU,src.trans same.symm,
    (keepsInk read st.on later.on).symm.trans shade⟩

theorem fromNeighbor (st : stands e c i q) (later : stands e c i t)
    (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (src : stands e c k q) (pos : k.val = i.val + sign r)
    (space : near (installed g).plan e.j.n e.x (body e.j c i.val)) (endAt : q ≤ e.stop)
    (shade : ink e c i q = ink e c k q) :
    limitAt e c i t r = limitAt e c k q r := by
  obtain ⟨eq,see⟩ := st.next src space endAt pos
  have see := see shade
  have place : ((atCol e.j c i.val q).side r).2.core.val.addr.val =
      (col e.j c i.val q).core.val.addr.val + sign r := by
    rw [eq,src.addr,st.addr,pos]
  have live := congrArg D.kind eq
  unfold limitAt
  rw [(readout read st.on later.on).1]
  unfold endsStep
  dsimp only
  rw [ite_eq_left ⟨st.on,see,live.trans src.on,place⟩,eq]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
