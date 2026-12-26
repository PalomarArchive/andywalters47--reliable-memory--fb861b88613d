module

public import Gacs.Paper.S17.Relight.SlowRow

/-! §17.2. §17.2 service from physical persistence alone on an interior strike. -/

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



/-- An actual interior history needs no supply of successful
donors, births, existing links or open-seam synchronizations.
If the exterior remains durable and interior members persist, the
charges for two inward fronts and one final interval fit together. -/
theorem slow : SlowGoal := by
  intro p d j e i v a b u r q f init big shape later last seen held
  let y := purged j.A u
  have time : y ≤ chargedEnd j u := le_self_add
  have strip := Slow.secure q f init big shape later time last seen held
  have first : v+200*j.s.high ≤ y :=
    watch_ready (j:=j) (le_self_add.trans later)
  have ready : v+200*j.s.high ≤ Slow.completeAt j y :=
    first.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have eq : Slow.completeAt j y + 2*j.s.high = chargedEnd j u := Slow.charged j u
  refine ⟨Slow.completeAt j y,ready,eq.le.trans last,?_,
    .inl (q.framed (T:=chargedEnd j u) r (fun k on o => (shape.cover k on o).2.1)
      (fun k on o w h => (seen k ⟨on,o⟩ w h).1) (le_self_add.trans eq.le))⟩
  intro t h
  have stop := h.2.le.trans eq.le
  have bt := (q.land.drySide.le.trans le_self_add).trans (ready.trans h.1)
  refine q.land.one_period f q.core q.room ⟨bt,stop.trans last⟩
    (Slow.joined strip f (by have := shape.l;omega) (by have := shape.h;omega) h.1 stop) ?_
  intro k on out _
  have ext : flank (j:=j) r k := by
    have := shape.l
    have := shape.h
    unfold outer at out
    exact ⟨on,by omega⟩
  have at' := (le_self_add.trans q.land.near.le).trans bt
  have young := q.age_through_budget shape.cover ext ⟨at',stop.trans (last.trans q.room.le)⟩
    (stop.trans last) (fun n g z d => seen n g z ⟨d.1,d.2.trans stop⟩)
  have := q.core.size
  omega

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
