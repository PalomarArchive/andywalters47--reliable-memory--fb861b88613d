module

public import Gacs.Paper.Gap15.Fork
public import Gacs.Paper.S17.MarkTrace

/-! G → §15.17, x3. Locate the outward exposed read paid by a real death of a member. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

/-- Visibility here is physical. The neighbor can be any live
kind, and the protected straddle exception is ruled out by age. -/
theorem brace_on (_m : member j.A x u)
    (end₀ : (j.occupant x u).age.val ≠ j.s.U-1)
    (test : guard j.M j.A.h x u true)
    (link : siblings (j.occupant x u) (j.occupant (Gap15.near j.A x r) u) r) :
    supportsAt (Control.cells (j.readControl x u)) r := by
  have adj := observesSide (j:=r) j.issuer (j.ground.regular.legal u) test
    (j.ground.letters _ link.1).1 (j.ground.letters _ link.2.1) (p.fits_ink j.n link.2.2.2.1)
  have e : (j.readControl x u).side r = j.cell (j.A.h (Gap15.near j.A x r) u) := by
    let i := Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x
    change j.cell ((ports j.M.L i).side r) = _
    change (ports j.M.L i).adjacent r = true at adj
    simp only [ports] at adj ⊢
    split at adj
    · rename_i on
      rw [ite_eq_left on.2]
      exact congrArg j.cell (Gap15.contactSite (A:=j.A) (x:=x) (t:=u) (j:=r) adj)
    contradiction
  refine ⟨⟨adj,?_⟩,fun q => (end₀ q.2).elim⟩
  change siblings (j.occupant x u) ((j.readControl x u).side r).2.repair.toCell r
  rw [e]
  exact link

/-- Away from the age cut a departing member had an exposed
side at the actual observation, whatever the clock counters. -/
theorem open_loss (m : member j.A x u)
    (end₀ : (j.occupant x u).age.val ≠ j.s.U-1)
    (test : guard j.M j.A.h x u true)
    (step : PhysicalRead j.A x u b) (dead : ¬(j.occupant x b).kind.live) :
    ∃ i, freeFace j.A x i u := by
  have f : Control.Follows (j.readControl x u) (j.cell (j.A.h x b)).2 :=
    j.physical (atTime j.A.h u) x _ step.called
  have l : (j.readControl x u).center.2.kind = .member := m
  have miss : (j.cell (j.A.h x b)).2.kind ≠ .member := by
    intro active
    apply dead
    change (j.cell (j.A.h x b)).2.kind.live
    rw [active]
    trivial
  rcases departure f l miss with finish|⟨_,_,c⟩
  · exact (end₀ finish.1.1).elim
  have side : ∃ i, ¬supportsAt (Control.cells (j.readControl x u)) i ∧
      ¬endCell i (j.occupant x u).toHead := by
    rcases c with ⟨i,a,k,_⟩|⟨_,i,_,a,k⟩
    · exact ⟨i,a,fun e => Control.purge_member _ l k (.inl ⟨l,e⟩)⟩
    exact ⟨i,fun g => a g.1,fun e => k (.inl ⟨l,e⟩)⟩
  obtain ⟨i,op,inside⟩ := side
  exact ⟨i,m,inside,fun z => op (j.brace_on m end₀ test z)⟩

/-- The last occupied interval before an actual loss supplies
a switch and the old held control letter at its physical read.
The lower-quarter deadline is needed for pricing the backward jump. -/
theorem lost_read (lt : a < b) (test : guard j.M j.A.h x b true)
    (live : ∀ v ∈ Set.Ico a b, (j.occupant x v).kind.live)
    (dead : ¬(j.occupant x b).kind.live) :
    switch j.A.h x b ∧ ∃ u, PhysicalRead j.A x u b ∧ u+j.A.M.P.lower/4 ≤ b := by
  have g := j.ground.regular
  obtain ⟨z,w,l,o⟩ := prior_at j.A (x:=x) g.right g.finite (zero_le.trans_lt lt)
  have sw : switch j.A.h x b := by
    refine .inr ⟨z,⟨w,l,o⟩,?_⟩
    intro eq
    obtain ⟨v,m,n⟩ := exists_between (max_lt lt l)
    have old := live v ⟨(le_max_left _ _).trans m.le,n⟩
    change (j.A.F (j.A.h x v)).kind.live at old
    rw [o v ((le_max_right _ _).trans_lt m) n,←eq] at old
    exact dead old
  refine ⟨sw,?_⟩
  obtain ⟨i,y,h,_⟩ := prior g.finite (zero_le.trans_lt lt) sw
  have d := max_lt lt h.1
  have occ := (j.ground.letters _ (live _ ⟨le_max_left a i,d⟩)).1
  change j.A.M.L.present (j.A.h x (max a i)) at occ
  rw [throughout g.right h (le_max_right _ _) d] at occ
  obtain ⟨u,k,v,p,eq,f⟩ := observation j.ground.tests g.right g.finite y h occ test
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) :
    0 < j.A.M.P.lower/4)).trans_le v
  exact ⟨u,⟨ub,p,f,fun _ e n => (throughout g.right h (k.le.trans e) n).trans eq.symm,
    fun _ r t sw' => t.not_ge (h.2.2 _ (k.trans r) sw')⟩,v⟩

end Stage
end
end Gacs.Paper.Frontier
