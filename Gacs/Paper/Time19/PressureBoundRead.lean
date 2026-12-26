module

public import Gacs.Paper.Time19.PressureNewEdge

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

theorem boundRead (st : stands e c i q) (later : stands e c i t)
    (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (hist : Step e (body e.j c i.val) q t) (r : Bool) :
    limitAt e c i t r = i.val ∨ limitAt e c i t r = limitAt e c i q r ∨ (∃ k : Address e.j.s, k.val = i.val + sign r ∧
        stands e c k q ∧ limitAt e c k q r = limitAt e c i t r) := by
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
    · exact .inr (.inr ⟨k,place,src,by rw [limitAt,eq];exact write.symm⟩)
    · exact .inl (own r)
  exact .inr (.inl write)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
