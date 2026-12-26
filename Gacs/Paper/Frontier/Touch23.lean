module

public import Gacs.Paper.Frontier.Seen23

/-! §§10,18.1. Two occupied tested cells one width apart are adjacent for the deployed
program, on the physical floor and on every simulated one. Nothing asks for a member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

theorem looksAdj {s : Level} {b : ℕ} (q : Ten.Input (Live.Cell s b)) (d : Bool)
    (home : q.center.raw.2.kind.live) (peer : (q.side d).raw.2.kind.live) :
    (Live.looks q).adjacent d = q.adjacent d := by
  have a : q.center.raw.2.kind ≠ .vac := by
    intro bad
    rw [bad] at home
    exact (show ¬(Kind.vac : Kind).live by simp [Kind.live]) home
  exact ite_eq_left (And.intro a peer)

/-- Raw adjacency survives the caller's masking between two occupied cells. -/
theorem joins (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (d : Bool)
    (home : (P.cell n q.center).2.kind.live) (peer : (P.cell n (q.side d)).2.kind.live)
    (hue : (P.cell n q.center).2.core.val.color = (P.cell n (q.side d)).2.core.val.color)
    (adj : (Fourteen.ports (P.floor n).L q).adjacent d = true) :
    (Caller.Field.portsAt P n q).adjacent d = true := by
  cases n with
  | zero =>
    have lift (v : (P.floor 0).S) (h : (P.cell 0 v).2.kind.live) :
        (siteLetter P.low v.1).1 = P.cell 0 v := by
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
    refine (looksAdj w d c b).trans (decide_eq_true (.inr ?_))
    change (neighborhood P.low (Caller.triple P q)).center.1.2.core.val.color =
      ((neighborhood P.low (Caller.triple P q)).side d).1.2.core.val.color
    rw [mid,side]; exact hue
  | succ n =>
    let x := Caller.upper P n q
    let w := Live.Access.input x.blur
    have vis : (x.data.side d).2.1.kind ≠ .vac ∧ (x.data.side d).2.1.kind ≠ .latent :=
      Eq.mpr (congrArg Kind.live (Caller.upper_kind q d)) peer
    obtain ⟨paint,e⟩ := Caller.upper_seen q d peer
    have c : (w.side d).raw.2.kind.live := by
      have r : (w.side d).raw.2 = (x.blur.data.side d).2.1 := by cases d <;> rfl
      rw [r,e]; exact peer
    have joined : q.adjacent d = true := by
      change (if _ then q.adjacent d else false) = true at adj
      split at adj
      · exact adj
      · cases adj
    have here : w.adjacent d = q.adjacent d := ite_eq_left ⟨show q.center.2.1.kind ≠ .vac from home.1,vis⟩
    exact (looksAdj w d home c).trans (here.trans joined)

end
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {u : Time}

/-- The row read by an occupied tested cell shows an occupied cell one width away as adjacent. -/
theorem joinedAt {r : Bool} (l : (j.A.F (j.A.h x u)).kind.live)
    (peer : (j.A.F (j.A.h (Gap15.near j.A x r) u)).kind.live)
    (hue : (j.A.F (j.A.h x u)).color = (j.A.F (j.A.h (Gap15.near j.A x r) u)).color)
    (test : guard j.M j.A.h x u true) :
    (Rack23.rowAt a j x u).adjacent r = true := by
  have adj := observesSide (j:=r) j.issuer (j.ground.regular.legal u) test
    (j.ground.letters _ l).1 (j.ground.letters _ peer) (j.ground.fitting _ _ hue)
  change (Fourteen.ports j.M.L (Caller.Field.readAt a j x u)).adjacent r = true at adj
  have tc := touches j l peer test
  have side : (Caller.Field.readAt a j x u).side r = j.A.h (Gap15.near j.A x r) u := tc.2
  refine joins a.frame j.n (Caller.Field.readAt a j x u) r l ?_ ?_ adj
  · rw [side]; exact peer
  · rw [side]; exact hue

#print axioms joinedAt
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
