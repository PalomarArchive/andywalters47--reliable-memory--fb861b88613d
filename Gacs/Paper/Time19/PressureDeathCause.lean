module

public import Gacs.Paper.Time19.PressureAgreeOn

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

variable {m : ℕ}

theorem guardFirst (st : stands e c i q) (clear : steady e c q) (seed : Seeded)
    (cap : q ≤ e.stop) (ok : ¬conflict e c i q) (r : Bool) :
    Control.covered (col e.j c i.val q).core.val r ∨
      Seventeen.supportsAt (cells (atCol e.j c i.val q)) r := by
  have space := (clear i q le_rfl st).1
  have age := beforeCompute g e (seed g e.j) (room1024 e) _ space q cap st.1
  change (col e.j c i.val q).core.val.age.val < e.j.s.compute at age
  have ready := (Gap15.affordable (s:=e.j.s) (huge g)).fit
  have ages := stages e.j.s
  have small : (col e.j c i.val q).core.val.age.val < Gap15.stopAt e.j.s := by omega
  by_cases exposed : outward (col e.j c i.val q).core.val r ∨ i.val = center e.j.s
  · exact .inl (.inr (.inr (.inr ⟨st.on,exposed.imp_right (st.addr.trans ·),.inl small⟩)))
  have off : i.val ≠ center e.j.s := fun same => exposed (.inr same)
  have face : outward (col e.j c i.val q).core.val (!r) := by
    unfold outward at exposed ⊢
    rw [st.addr] at exposed ⊢
    have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
    cases r <;> simp at exposed ⊢ <;> omega
  obtain ⟨k,w,close⟩ := lineage seed g e c q cap clear i st off
  obtain rfl : w = r := sameDirection close.1 face
  obtain ⟨side,seen⟩ := st.next close.2.2.1 space cap close.2.1
  have seen := seen close.2.2.2
  refine .inr ⟨⟨seen,?_⟩,fun cut => ?_⟩
  · change siblings (col e.j c i.val q).core.val ((atCol e.j c i.val q).side w).2.core.val w
    rw [side];exact related close st ok
  have high : (col e.j c i.val q).core.val.age.val = e.j.s.U-1 := cut.2
  omega

/-- In a steady home a cell which has been told of a further one still sees its neighbour. -/
theorem unsevered (st : stands e c i q) (clear : steady e c q) (seed : Seeded)
    (cap : q ≤ e.stop) (r : Bool) : ¬severed (atCol e.j c i.val q) r := by
  rintro ⟨_,_,on,lone⟩
  rcases (endpointTrace seed g e c q cap clear q le_rfl i st r).1 with own|⟨k,u,pos,dt,atU,_,shade⟩
  · exact on (Subtype.ext (own.trans st.addr.symm))
  have here := clear.stay seed cap atU dt.le le_rfl
  obtain ⟨side,seen⟩ := st.next here (clear i q le_rfl st).1 cap pos
  refine lone ⟨seen (shade.trans (inkStays seed cap clear atU dt.le le_rfl)),?_,?_⟩
  · rw [side]; exact here.on
  · change ((atCol e.j c i.val q).side r).2.core.val.addr.val = (col e.j c i.val q).core.val.addr.val + sign r
    rw [side,here.addr,st.addr,pos]

theorem StartLoss.cause (s : StartLoss e c i q m) (seed : Seeded) (cap : q ≤ e.stop) :
    rival (atCol e.j c i.val q) ∨ conflict e c i q := by
  apply or_iff_not_imp_right.mpr
  intro ok
  have call : charged (atCol e.j c i.val q) := by
    by_contra absent
    have bad := s.exit
    rw [timerOut,ite_eq_right absent] at bad
    contradiction
  have space := (s.base i q le_rfl s.old).1
  obtain ⟨main,sub⟩ := noArms seed space cap
  have held := guardFirst s.old s.base seed cap ok
  rcases call.resolve_left main with win|⟨r,bad,bare,_⟩|⟨_,r,_,bad,bare⟩|arm|⟨⟨_,bad⟩,_⟩|timeout
  · exact win
  · exact (bad ((held r).resolve_left
      (bare.resolve_right (unsevered s.old s.base seed cap r)))).elim
  · exact (bad ((held r).resolve_left bare).1).elim
  · exact (sub arm).elim
  · exact Kind.noConfusion (s.old.on.symm.trans bad)
  exact (timeout.1.2.2.1.not_ge
    (beforeCompute g e (seed g e.j) (room1024 e) _ space q cap s.old.on).le).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
