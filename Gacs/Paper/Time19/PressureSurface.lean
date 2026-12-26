module

public import Gacs.Paper.Time19.PressureSurfaceGoal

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

theorem foreignBid : Foreign := by
  intro seed g e c u cap clear i st win
  obtain ⟨r,paid,_⟩ := win
  have ok := ordered seed cap clear
  have last : ∀ k, stands e c k u → further r k.val i.val := by
    intro k other
    by_contra farther
    obtain ⟨m,src,place,_⟩ := ok.toward seed st other farther
    have separate : ((atCol e.j c i.val u).side r).2.core.val.addr.val ≠
        (col e.j c i.val u).core.val.addr.val + sign r := paid.2.2.2.2.2.2.1.2
    rw [(st.next src (clear i u le_rfl st).1 cap place).1,src.addr,st.addr] at separate
    exact separate place
  refine ⟨r,st,paid,last,?_⟩
  obtain ⟨k,live,eq⟩ := endpointAt seed cap clear st r
  exact further.same (by rw [←eq]; exact last k live)
    (st.extendsFrom (st.ready seed clear cap le_rfl) r)

theorem surface : Surface := by
  intro seed g e c q cap clear i old exit
  have ordinary : ∀ t ≤ q, ¬atypical e c t :=
    fun t before => ordinaryRead seed (before.trans cap) (clear.earlier before)
  have call : charged (atCol e.j c i.val q) := by
    by_contra idle
    rw [timerOut,ite_eq_right idle] at exit
    contradiction
  rcases orBid old clear seed cap call with win|broke
  · have hi : 0 < e.j.s.high := e.j.M.P.pos.trans_le e.j.M.P.ordered
    exact ⟨q,le_rfl,lt_add_of_pos_right _ (by positivity),
      foreignBid seed g e c q cap clear i old win⟩
  obtain ⟨k,r,close,bad⟩ := disagreement seed cap clear ordinary old broke
  obtain ⟨u,look,earlier⟩ := timerBack seed g e c q cap clear i old exit
  have early : u ≤ q := le_self_add.trans look.2.1
  have agree := (oneMatch seed cap clear ordinary old close
    (fun t _ l => (ordered seed cap clear).paired t l i k r) look.1 look.2.1 look.2.2).resolve_left bad
  rcases orBid look.1 (clear.earlier early) seed (early.trans cap) earlier with win|other
  · exact ⟨u,early,look.2.2,foreignBid seed g e c u (early.trans cap)
      (clear.earlier early) i look.1 win⟩
  obtain ⟨k',r',link,split⟩ := disagreement seed (early.trans cap) (clear.earlier early)
    (fun t h => ordinary t (h.trans early)) look.1 other
  obtain ⟨rfl,rfl⟩ := (close.back seed clear cap old early look.1).forced link
  exact (split agree).elim

theorem exposedLoss : ExposedLoss := by
  intro seed g e y n loss last c
  rcases direct seed g e y n loss last with out|⟨i,q,m,price,w,_⟩
  · exact .inl out
  have paid := w.before.le.trans ((Nat.cast_le.mpr (Nat.succ_le_succ price)).trans last)
  exact .inr ⟨i,q,m,price,w,surface seed g e c q paid w.base i w.old w.exit⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
