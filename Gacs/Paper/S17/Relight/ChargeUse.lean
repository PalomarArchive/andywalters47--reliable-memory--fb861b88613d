module

public import Gacs.Paper.S17.Relight.ChargeFirst
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Recovery under just the actual physical interruptions. -/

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



/-- The simultaneous induction uses membership alone. A failed
safety test or an age at the modular cut cannot end it. -/
theorem live_to {r : Rims j.s} (q : e.Urgent i v a b)
    (f : funded j.s) (lane : e.Lane r) (stop : t ≤ e.v)
    (guarded : ¬e.firstCharge r v a t) : e.exterior r a t := by
  intro k side c date
  let P := fun c : Config ℤ j.L.S => ∀ l, flank (j:=j) r l →
    (j.A.F (c (Nineteen.place j.s e.y l))).kind = .member
  suffices h : P (atTime j.h c) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=c) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact (q.start_row pos.1 ⟨h.1,early⟩).1
  by_contra gone
  have wt := h.2.trans date.2
  obtain ⟨n,ext,z,lo,rest⟩ := q.first_charge f lane pos later (wt.trans stop)
    (fun n g u d => old u d n g) gone
  exact guarded ⟨n,ext,z,⟨lo.1,lo.2.trans wt⟩,rest⟩

/-- The two-front proof now uses no exterior retention, error
budget or warm timer as an input. Only a first loss can cost it. -/
theorem charge : ChargeGoal := by
  intro p d j e i v a b u r q f init big lane low high guard held
  exact hold q f init big lane low high (live_to q f lane (high.trans q.room.le) guard) held

/-- Every long opening that has no physical loss is enough.
The remaining alternatives pass directly to survival. -/
theorem after_charge (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (work : e.relink) : e.settle := by
  intro i v a b r actual pending gaps
  by_cases ok : e.lit v
  · exact ok
  refine work actual pending gaps (.inr ?_)
  intro s lane u l h
  by_cases g : e.firstCharge s v a (chargedEnd j u)
  · exact .inl g
  have fail := fun kept => ok (charge actual.toUrgent f init big lane l h g kept)
  obtain ⟨w,date,k,kl,kh,sw,gone,old,_⟩ := Chain.losing fail
  exact .inr ⟨k,kl,kh,w,date,sw,gone,old⟩

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
