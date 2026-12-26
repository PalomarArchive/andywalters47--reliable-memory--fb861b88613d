module

public import Gacs.Paper.S17.TicketLoss
public import Gacs.Paper.S17.LaneStart

/-! §16.4 clock endpoints. Charge the first genuine loss after any real contact. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15 Seventeen.Locus
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {dir : Bool} {n i : ℕ}

/-- A run starting on a linked pair and ending on a split pair
has a first split on the integer grid. The initial read may
occur strictly between two grid dates. -/
theorem first_split (hit : j.contact x dir a) (gone : ¬j.contact x dir b)
    (order : a ≤ b) :
    ∃ t, a < t ∧ t ≤ b ∧ (∀ z ∈ Set.Ico a t, j.contact x dir z) ∧ ¬j.contact x dir t := by
  by_contra n
  apply gone
  let P (w : Config ℤ (SelfOrg.layer p.orbit j.n).S) :=
    siblings (j.A.F (w x)).toCell (j.A.F (w (Gap15.near j.A x dir))).toCell dir
  refine row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ (t:=b) ⟨order,le_rfl⟩
  intro t k old
  rcases k.1.eq_or_lt with e|e
  · subst t; exact hit
  by_contra c
  exact n ⟨t,e,k.2,old,c⟩

/-- If contact is ever lost then one endpoint has a real
March renewal near the meeting, at most two upper dwells
afterwards and strictly less than one dwell beforehand. -/
theorem loss_ticket (f : funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A (Gap15.near j.A x dir) a b)
    (warm : a+2*j.M.P.upper ≤ u) (ub : u ≤ b)
    (hit : j.contact x dir u) (gone : ¬j.contact x dir b) :
    ∃ z, z ≤ b ∧ u < z+j.M.P.upper ∧ z < u+2*j.M.P.upper ∧
      (j.ticket x z ∨ j.ticket (Gap15.near j.A x dir) z) := by
  obtain ⟨v,uv,vb,linked,split⟩ := j.first_split hit gone ub
  have au : a ≤ u := (le_add_right le_rfl).trans warm
  have soon : v < u+2*j.M.P.upper :=
    lt_of_not_ge fun paid => split (j.glue_at f (left.during au uv.le vb)
      (right.during au uv.le vb) paid linked)
  have av := au.trans uv.le
  by_contra n
  apply split
  apply j.keeps_recent f (left.during le_rfl av vb) (right.during le_rfl av vb)
    (warm.trans uv.le) ⟨u,au,uv,linked⟩
  · exact fun t t₀ t₁ tic => n ⟨t,t₀.trans vb,uv.trans t₁,t₀.trans_lt soon,Or.inl tic⟩
  exact fun t t₀ t₁ tic => n ⟨t,t₀.trans vb,uv.trans t₁,t₀.trans_lt soon,Or.inr tic⟩

end Stage

end
end Gacs.Paper.Frontier
