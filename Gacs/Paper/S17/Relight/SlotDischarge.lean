module

public import Gacs.Paper.S17.Relight.SlotUse

/-! §17.2. Apply the service test to the real requested incidents. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



/-- Every requested slot with both faces and all members retained
either delivers the required two dwells or has a specific impediment
at the rear, the bid, or the seam. Exterior and member losses carry
their own witnesses. -/
theorem slot_or_cost {r : Rims j.s} {n : ℕ} (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Lane r) (index : n < 1100) :
    e.lit v ∨ e.Cost r v a b (slot j v n) := by
  let u := slot j v n
  by_cases out : e.planted r a (j.warmEnd u r)
  case neg =>
    have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
    have h : r.R < j.s.Q := by have := shape.h;omega
    have last := (slot_dates v l h index).2
    exact .inr (.face (fun ok => out (through_slots q f shape last ok)) out)
  by_cases stay : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r)
  case neg =>
    obtain ⟨w,date,k,l,h,sw,gone,old,_⟩ := Chain.losing stay
    exact .inr (.death out k l h ⟨w,date,sw,gone,old⟩)
  by_cases rear : j.inherited e.y r (purged j.A u) (j.warmEnd u r)
  case neg => exact .inr (.line out stay rear)
  by_cases bid : Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)
  · exact .inr (.bid out stay bid)
  by_cases join : j.seams e.y u r
  · exact .inl (live_service q f init big shape index out stay rear bid join)
  exact .inr (.seam out stay join)

/-- Application to the original scar quantifier. A single opportunity
on any band settles the request. Only the unhandled physical cases
go to the caller. -/
theorem use_slots (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (work : e.delayed) : e.outstanding := by
  intro i v a b old q pending
  by_cases edge : e.nearEdge
  · exact work q pending (.inl edge)
  by_cases all : ∀ r, e.Lane r → ∀ n < 1100, e.Cost r v a b (slot j v n)
  · exact work q pending (.inr ⟨locate_band q.hitSite edge,all⟩)
  push Not at all
  obtain ⟨r,shape,n,idx,free⟩ := all
  exact (slot_or_cost q.toUrgent f init big shape idx).resolve_right free
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
