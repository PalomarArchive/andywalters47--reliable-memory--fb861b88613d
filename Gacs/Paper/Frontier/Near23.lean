module

public import Gacs.Paper.Frontier.Sight23

/-! §§10,18.1. A tested occupied cell and the occupied cell standing within two widths of it on
one side: that cell is the one read, and the row shows them adjacent exactly when they stand
one width apart. This is what a seam off the grid needs. Nothing asks for a member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {u : Time}

/-- The occupied cell within two widths on a side is the neighbour. -/
theorem neighbour {r : Bool} (l : (j.A.F (j.A.h x u)).kind.live)
    (peer : (j.A.F (j.A.h y u)).kind.live) (side : Ten.nearSide j.M.B x r y)
    (test : Fourteen.guard j.M j.A.h x u true) :
    Ten.neighbor j.M.L j.M.B (atTime j.A.h u) x r y := by
  refine ⟨(j.ground.letters _ l).1,(j.ground.letters _ peer).1,side,?_⟩
  intro z s e
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  apply test u le_rfl le_self_add u ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
  refine ⟨z,Ten.in_I.mpr ?_,e⟩
  cases r <;> simp only [Ten.straddles,Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at s side ⊢ <;>
    omega

/-- It is the cell that is read, and the raw read says whether they stand one width apart and fit. -/
theorem nears {r : Bool} (l : (j.A.F (j.A.h x u)).kind.live)
    (peer : (j.A.F (j.A.h y u)).kind.live) (side : Ten.nearSide j.M.B x r y)
    (test : Fourteen.guard j.M j.A.h x u true) :
    (Caller.Field.readAt a j x u).side r = j.A.h y u ∧
      (Caller.Field.readAt a j x u).adjacent r =
        decide (y = Ten.shift x r j.M.B ∧ j.M.L.fits (j.A.h x u) (j.A.h y u)) := by
  have pe := Ten.port_of_neighbor _ (j.ground.regular.legal u) (neighbour a j l peer side test)
  exact ⟨congrArg Prod.fst pe,congrArg Prod.snd pe⟩

/-- Two occupied cells fit exactly when they have one color. -/
theorem fits_live {v w : j.L.S} (l : (j.A.F v).kind.live) (peer : (j.A.F w).kind.live) :
    j.M.L.fits v w ↔ (j.A.F v).color = (j.A.F w).color := by
  refine ⟨fun h => ?_,fun h => j.ground.fitting _ _ h⟩
  rcases (a.design.toTower.fits_iff j.n (j.ground.letters _ l).1 (j.ground.letters _ peer).1).mp h with ⟨_,k|k⟩|k
  · exact (l.2 k).elim
  · exact (peer.2 k).elim
  · exact k

/-- On the physical floor two occupied cells which the program sees as adjacent have one color. -/
theorem lowHue (P : Tower) (q : Ten.Input (P.floor 0).S) (d : Bool)
    (home : (P.cell 0 q.center).2.kind.live) (peer : (P.cell 0 (q.side d)).2.kind.live)
    (adj : (Caller.Field.portsAt P 0 q).adjacent d = true) :
    (P.cell 0 q.center).2.core.val.color = (P.cell 0 (q.side d)).2.core.val.color := by
  have lift (v : (P.floor 0).S) (h : (P.cell 0 v).2.kind.live) : (siteLetter P.low v.1).1 = P.cell 0 v := by
    have e : v.2 = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      erw [Tower.cell,ite_eq_left bad] at h
      exact (show ¬(Kind.vac : Kind).live by simp [Kind.live]) h
    erw [Tower.cell,e]
    rfl
  let w := Physical.old (neighborhood P.low (Caller.triple P q))
  have side : ((neighborhood P.low (Caller.triple P q)).side d).1 = P.cell 0 (q.side d) := by
    have eq : (neighborhood P.low (Caller.triple P q)).side d = siteLetter P.low (q.side d).1 := by
      cases d <;> rfl
    rw [eq]; exact lift _ peer
  have mid : (neighborhood P.low (Caller.triple P q)).center.1 = P.cell 0 q.center := lift _ home
  have b : (w.side d).raw.2.kind.live := by
    change ((neighborhood P.low (Caller.triple P q)).side d).1.2.kind.live
    rw [side]; exact peer
  have c : w.center.raw.2.kind.live := by
    change (neighborhood P.low (Caller.triple P q)).center.1.2.kind.live
    rw [mid]; exact home
  have h : Control.fits True (neighborhood P.low (Caller.triple P q)).center.1
      ((neighborhood P.low (Caller.triple P q)).side d).1 :=
    of_decide_eq_true ((looksAdj w d c b).symm.trans adj)
  rw [mid,side] at h
  rcases h with ⟨_,k|k⟩|k
  · exact (home.2 k).elim
  · exact (peer.2 k).elim
  · exact k

/-- The row shows the two adjacent exactly when they stand one width apart and have one color. -/
theorem nearRow {r : Bool} (l : (j.A.F (j.A.h x u)).kind.live)
    (peer : (j.A.F (j.A.h y u)).kind.live) (side : Ten.nearSide j.M.B x r y)
    (test : Fourteen.guard j.M j.A.h x u true) :
    (Rack23.rowAt a j x u).adjacent r =
      decide (y = Ten.shift x r j.M.B ∧ (j.A.F (j.A.h x u)).color = (j.A.F (j.A.h y u)).color) := by
  have nr := nears a j l peer side test
  have peer' : (j.A.F ((Caller.Field.readAt a j x u).side r)).kind.live := by rw [nr.1]; exact peer
  by_cases e : y = Ten.shift x r j.M.B ∧ (j.A.F (j.A.h x u)).color = (j.A.F (j.A.h y u)).color
  · rw [decide_eq_true e]
    refine joins a.frame j.n (Caller.Field.readAt a j x u) r l peer' ?_ ?_
    · rw [nr.1]; exact e.2
    · change (if _ then (Caller.Field.readAt a j x u).adjacent r else false) = true
      rw [ite_eq_left ⟨(j.ground.letters _ l).1,by rw [nr.1]; exact j.ground.letters _ peer⟩,nr.2]
      exact decide_eq_true ⟨e.1,j.ground.fitting _ _ e.2⟩
  · rw [decide_eq_false e]
    apply Bool.eq_false_iff.mpr
    intro on
    rcases Nat.eq_zero_or_pos j.n with z|up
    · have one : j.M.B = 1 := by change Eleven.B a.design.plan.R j.n = 1; rw [z]; rfl
      refine e ⟨?_,?_⟩
      · rw [one] at side ⊢
        unfold Ten.shift
        cases r <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega
      · have low (n : ℕ) (z : n = 0) (q : Ten.Input (a.frame.floor n).S) (home : (a.frame.cell n q.center).2.kind.live)
            (there : (a.frame.cell n (q.side r)).2.kind.live) (adj : (Caller.Field.portsAt a.frame n q).adjacent r = true) :
            (a.frame.cell n q.center).2.core.val.color = (a.frame.cell n (q.side r)).2.core.val.color := by
          subst z
          exact lowHue a.frame q r home there adj
        have h : (j.A.F (j.A.h x u)).color = (j.A.F ((Caller.Field.readAt a j x u).side r)).color :=
          low j.n z (Caller.Field.readAt a j x u) l peer' on
        rwa [nr.1] at h
    · have t := touched a.frame j.n (Caller.Field.readAt a j x u) r up on
      unfold Fourteen.ports at t
      simp only at t
      split at t
      · rw [nr.2] at t
        have f := of_decide_eq_true t
        exact e ⟨f.1,(fits_live a j l peer).mp f.2⟩
      · exact Bool.noConfusion t

#print axioms nears
#print axioms nearRow
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
