module

public import Gacs.Paper.S17.Relight.LastingPrice

/-! §17.2. All later observations on a mature member pair stay linked. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


open Seventeen.Locus Seventeen.Seam
namespace Lasting
variable {dir : Bool} {u : Time}


/-- No March ticket is affordable on either side of the first
new meeting. The synchronization calls alone preserve that contact. -/
theorem first_after : NewContact := by
  intro p d j x dir a u b f left right warm ub gap hit
  have late : a+2*j.M.P.upper ≤ u :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) warm
  by_contra last
  obtain ⟨t,tb,before,after,side⟩ := j.loss_ticket f left right late ub hit last
  rcases side with l|r
  · exact margin f left right warm ub gap hit tb before after l
  have left' : MemberRun j.A (near j.A (near j.A x dir) (!dir)) a b := by
    rwa [opposite_pitch]
  exact margin f right left' warm ub
    (fun z h y => gap z h (opposite_contact.mp y)) (opposite_contact.mpr hit) tb before after r

/-- On a pair that has remained in place for 41 high dwells, a
single actual contact suffices, including one between switches.
Either the early observations have already established a lasting
joint, or a long prior gap pays for the first subsequent contact. -/
theorem permanent : Target := by
  intro p d j x dir a u b f left right warm ub hit
  by_contra gone
  obtain ⟨v,early,limit,gap⟩ :=
    j.no_hidden_loss f left right (warm.trans ub) gone
  have av := le_self_add.trans early
  have vu := le_self_add.trans (limit.trans warm)
  let P (c : Config ℤ j.L.S) :=
    ¬siblings (j.A.F (c x)).toCell (j.A.F (c (near j.A x dir))).toCell dir
  suffices bad : P (atTime j.h u) from bad hit
  refine row_induction (g:=j.h) (a:=v) (b:=u) (grid p.qread j.w j.n) P ?_ ⟨vu,le_rfl⟩
  intro t w old joint
  by_cases late : v+11*j.M.P.upper ≤ t
  · exact gone (first_after f (left.during av (vu.trans ub) le_rfl) (right.during av (vu.trans ub) le_rfl)
      late (w.2.trans ub) old joint)
  exact gap t ⟨w.1,le_of_not_ge late⟩ joint

end Lasting
end Stage

end
end Gacs.Paper.Frontier
