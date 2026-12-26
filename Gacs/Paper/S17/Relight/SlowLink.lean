module

public import Gacs.Paper.S17.Relight.SlowUse
public import Gacs.Paper.S17.Relight.SlowPin

/-! §17.2. Admit a long or short attempt at any allowed interior opening. -/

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



/-- Every single long attempt is sufficient unless a real exterior
problem or a first physical loss intervenes. -/
theorem long_attempt {r : Rims j.s} {u : Time} (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Lane r) (later : v+45490*j.s.high ≤ u)
    (last : chargedEnd j u ≤ v+60000000*j.s.high) :
    e.lit v ∨ e.Disruption r v a b u := by
  by_cases ext : e.planted r a (chargedEnd j u)
  case neg =>
    exact .inr (.flank (fun test => ext (through_slots q f shape last test)) ext)
  by_cases hold : Chain.stays j e.y r (purged j.A u) (chargedEnd j u)
  · exact .inl (slow q f init big shape later last ext hold)
  obtain ⟨w,date,k,l,h,sw,gone,old,_⟩ := Chain.losing hold
  exact .inr (.lost ext k l h ⟨w,date,sw,gone,old⟩)

/-- Recover the earlier service statement using both reductions.
This is a disjunction of opportunities on a single actual history. -/
theorem after_disruption (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (work : e.settle) : e.delayed := by
  intro i v a b r actual pending due
  rcases due with edge|⟨band,_⟩
  · exact work actual pending (.inl edge)
  by_cases ok : e.lit v
  · exact ok
  refine work actual pending (.inr ⟨band,fun w lane => ⟨?_,?_⟩⟩)
  · exact fun _ l h => (long_attempt actual.toUrgent f init big lane l h).resolve_left ok
  exact fun _ h => (events actual.toUrgent f init big lane h).resolve_left ok

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
