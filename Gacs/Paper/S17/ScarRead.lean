module

public import Gacs.Paper.S17.ScarBond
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

/-! §17.2. Outer clocks still agree on the actual read, irrespective of the open inward face. -/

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

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- A faster backward correction would need an outward member
that is no longer in this wing, or is already at the cut. -/
theorem wing_read (f : funded j.s) (side : e.wing k)
    (date : t ∈ Set.Icc a e.v)
    (seen : ∀ n, e.wing n → ∀ u ∈ Set.Icc a t, e.durable n u) :
    outsideFits (j.readControl (Nineteen.place j.s e.y k) t) := by
  let y := Nineteen.place j.s e.y k
  have main := q.wing_life side date (seen k side)
  intro r _ match₀ further
  have pos := q.still_at f side.1 main
  obtain ⟨l,g,eq⟩ := side.next pos match₀ further
  have peer : MemberRun j.A (near j.A y r) a t := by
    rw [show near j.A y r = _ from eq]
    exact q.wing_life g date (seen l g)
  have inside : ¬endCell r (j.occupant y t).toHead := by
    intro corner
    have nxt := match₀.next
    have bounds := match₀.that.2
    have w := match₀.this.2
    change (index (Control.cells (j.readControl y t)).center.toHead) = _ at corner
    rw [index,Int.emod_eq_of_lt w.1 w.2] at corner
    have : (p.lev j.n).Q = (atLevel p.base j.n).Q := rfl
    cases r <;> simp only [endAddr,sign,ite_true,Bool.false_eq_true,ite_false] at nxt corner <;>
      omega
  have bond := q.bond f side.1 main peer inside
  have one := seen k side t ⟨date.1,le_rfl⟩
  have two := peer.live _ ⟨date.1,le_rfl⟩
  have link := (j.contact_at one.1 two (main.tests t ⟨date.1,le_rfl⟩)).2
  change commonOn (j.occupant y t) ((j.readControl y t).side r).2.repair.toCell
  change (j.readControl y t).side r = j.cell (j.h (near j.A y r) t) at link
  rw [link]
  have low : (j.A.F (j.h (near j.A y r) t)).age.on < j.s.U-1 := by
    rw [show near j.A y r = _ from eq]
    exact (seen _ g t ⟨date.1,le_rfl⟩).2
  exact common_on (Thirteen.link_facts _ _ _ bond).1 one.2 low
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
