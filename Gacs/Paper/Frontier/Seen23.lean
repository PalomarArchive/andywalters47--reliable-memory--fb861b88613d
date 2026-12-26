module

public import Gacs.Paper.Frontier.Rail23
public import Gacs.Paper.Frontier.Column23
public import Gacs.Paper.S17.ScarPrice
public import Gacs.Paper.S17.ClockContact

/-! §§10,18. What any occupied tested cell reads: its own stored bank, the bank of an
occupied nearest neighbour, and one genuine earlier read behind each switch. Nothing here
asks for a member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

/-- An occupied cell sees itself. -/
theorem itself (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S)
    (live : (P.cell n q.center).2.kind.live) :
    (Caller.Field.portsAt P n q).center.head =
      Live.face (P.cell n q.center).2 (Caller.bank P n q.center).fresh ∧
    (Caller.Field.portsAt P n q).center.old = Caller.bank P n q.center := by
  cases n with
  | zero =>
    have e : q.center.2 = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      erw [Tower.cell,ite_eq_left bad] at live
      exact (show ¬(Kind.vac : Kind).live by simp [Kind.live]) live
    erw [Tower.cell,Caller.bank,e]
    exact ⟨rfl,rfl⟩
  | succ n => exact ⟨rfl,rfl⟩
end

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {D : Design} {δ : ℝ} (j : Stage D δ) {x : ℤ} {a t u : Time}

/-- The read behind a switch of any occupied column. -/
theorem before (lt : a < t) (test : guard j.M j.A.h x t true) (sw : switch j.A.h x t)
    (live : ∀ v ∈ Set.Ico a t, (j.A.F (j.A.h x v)).kind.live) :
    ∃ u, PhysicalRead j.A x u t := by
  have g := j.ground.regular
  obtain ⟨i,y,h,_⟩ := Thirteen.prior g.finite (zero_le.trans_lt lt) sw
  have d := max_lt lt h.1
  have occ := (j.ground.letters _ (live _ ⟨le_max_left a i,d⟩)).1
  change j.A.M.L.present (j.A.h x (max a i)) at occ
  rw [throughout g.right h (le_max_right _ _) d] at occ
  obtain ⟨u,k,v,p,eq,f⟩ := observation j.ground.tests g.right g.finite y h occ test
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) :
    0 < j.A.M.P.lower/4)).trans_le v
  exact ⟨u,⟨ub,p,f,fun _ e n => (throughout g.right h (k.le.trans e) n).trans eq.symm,
    fun _ r s sw' => s.not_ge (h.2.2 _ (k.trans r) sw')⟩⟩

/-- An occupied nearest neighbour is the cell that is read, and it is adjacent if it has the same color. -/
theorem touches {r : Bool} (l : (j.A.F (j.A.h x u)).kind.live)
    (peer : (j.A.F (j.A.h (Gap15.near j.A x r) u)).kind.live)
    (test : guard j.M j.A.h x u true) :
    ((j.A.F (j.A.h x u)).color = (j.A.F (j.A.h (Gap15.near j.A x r) u)).color →
      (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x).adjacent r = true) ∧
      (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x).side r = j.A.h (Gap15.near j.A x r) u := by
  refine ⟨fun hue => ?_,rawSide (j:=r) j.issuer (j.ground.regular.legal u) test
    (j.ground.letters _ l).1 (j.ground.letters _ peer)⟩
  have adj := observesSide (j:=r) j.issuer (j.ground.regular.legal u) test
    (j.ground.letters _ l).1 (j.ground.letters _ peer) (j.ground.fitting _ _ hue)
  let i := Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x
  change (Fourteen.ports j.M.L i).adjacent r = true at adj
  simp only [Fourteen.ports] at adj
  split at adj
  · exact adj
  contradiction

#print axioms itself
#print axioms before
#print axioms touches
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
