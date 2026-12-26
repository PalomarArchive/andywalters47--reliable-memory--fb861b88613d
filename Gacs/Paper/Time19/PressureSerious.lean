module

public import Gacs.Paper.Time19.PressureRobustPair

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

theorem orBid (st : stands e c i q) (clear : steady e c q) (seed : Seeded)
    (cap : q ≤ e.stop) (call : charged (atCol e.j c i.val q)) :
    rival (atCol e.j c i.val q) ∨ conflict e c i q := by
  apply or_iff_not_imp_right.mpr
  intro ok
  have space := (clear i q le_rfl st).1
  obtain ⟨main,sub⟩ := noArms seed space cap
  have held := guardFirst st clear seed cap ok
  rcases call.resolve_left main with win|⟨r,bad,bare,_⟩|⟨_,r,_,bad,bare⟩|arm|⟨⟨_,bad⟩,_⟩|timeout
  · exact win
  · exact (bad ((held r).resolve_left
      (bare.resolve_right (unsevered st clear seed cap r)))).elim
  · exact (bad ((held r).resolve_left bare).1).elim
  · exact (sub arm).elim
  · exact Kind.noConfusion (st.on.symm.trans bad)
  exact (timeout.1.2.2.1.not_ge
    (beforeCompute g e (seed g e.j) (room1024 e) _ space q cap st.on).le).elim

theorem disagreement (seed : Seeded) (cap : q ≤ e.stop) (clear : steady e c q)
    (plain : ∀ t ≤ q, ¬atypical e c t) (st : stands e c i q) (bad : conflict e c i q) :
    ∃ k r, closer e c i k r q ∧ ¬concord e c i k q := by
  obtain ⟨k,r,close,lag|⟨grow,more,split⟩⟩ := bad
  · exact (lag (robustPair seed g e c q cap clear plain i k r st close)).elim
  refine ⟨k,r,close,fun good => ?_⟩
  obtain ⟨x,y⟩ := good st.on close.2.2.1.on grow more
  exact split.elim (fun z => z x) (fun z => z y)

theorem serious : Serious := by
  intro seed g e y n loss last c
  rcases firstDeath seed g e y n loss last with out|⟨i,q,m,price,w,reason⟩
  · exact .inl out
  have paid := w.before.le.trans ((Nat.cast_le.mpr (Nat.succ_le_succ price)).trans last)
  refine .inr ⟨i,q,m,price,w,or_iff_not_imp_right.mpr ?_⟩
  intro plain
  have ordinary : ∀ t ≤ q, ¬atypical e c t := fun t early h => plain ⟨t,early,h⟩
  rcases reason with win|broke
  · have hi : 0 < e.j.s.high := e.j.M.P.pos.trans_le e.j.M.P.ordered
    exact ⟨q,le_rfl,lt_add_of_pos_right _ (by positivity),win⟩
  obtain ⟨k,r,close,bad⟩ := disagreement seed paid w.base ordinary w.old broke
  obtain ⟨u,look,call⟩ := timerBack seed g e c q paid w.base i w.old w.exit
  have early : u ≤ q := le_self_add.trans look.2.1
  have agree := (oneMatch seed paid w.base ordinary w.old close
    (fun t _ l => robustPair seed g e c t (l.trans paid) (w.base.earlier l)
      (fun v h => ordinary v (h.trans l)) i k r) look.1 look.2.1 look.2.2).resolve_left bad
  rcases orBid look.1 (w.base.earlier early) seed (early.trans paid) call with win|other
  · exact ⟨u,early,look.2.2,win⟩
  obtain ⟨k',r',link,split⟩ := disagreement seed (early.trans paid) (w.base.earlier early)
    (fun t h => ordinary t (h.trans early)) look.1 other
  obtain ⟨rfl,rfl⟩ := (close.back seed w.base paid w.old early look.1).forced link
  exact (split agree).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
