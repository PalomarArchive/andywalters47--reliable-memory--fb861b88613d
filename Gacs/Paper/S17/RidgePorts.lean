module

public import Gacs.Paper.S17.Ridge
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

/-! §17.2. Genuine ports of the surviving exterior pieces. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Away from the two facing pitches all true inward ports see
ordinary siblings while the old pieces have survived. -/
theorem ridge_ports (f : funded j.s) (cover : e.contained r)
    (g : flank (j:=j) r k) (fixed : ¬lip (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t) :
    innerPortsOn (j.readControl (Nineteen.place j.s e.y k) t) := by
  let y := Nineteen.place j.s e.y k
  have main := q.standing cover g date seen
  refine ⟨q.quiet k g.1 ((cover k g.1 g.2).2.1) t date main,?_⟩
  intro d
  by_cases inside : endCell d (j.occupant y t).toHead
  · exact Or.inl inside
  have ne : (k:ℤ) ≠ endAddr j.s d := by
    change ¬ index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _ at inside
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; have := g.1; omega)] at inside
    exact inside
  obtain ⟨l,s,eq⟩ := companion (e:=e) g fixed ne
  have peer : MemberRun j.A (near j.A y d) a t := by
    rw [show near j.A y d = _ from eq]
    exact q.standing cover s date seen
  have bond := q.bond f g.1 main peer inside
  have one := seen k g t ⟨date.1,le_rfl⟩
  have two := peer.live _ ⟨date.1,le_rfl⟩
  have link := j.contact_on bond.2.2.2.1 one.1 two (main.tests t ⟨date.1,le_rfl⟩)
  have same : (j.readControl y t).side d = j.cell (j.h (near j.A y d) t) := link.2
  refine Or.inr ⟨⟨link.1,?_⟩,?_,?_,?_⟩
  · change siblings _ ((Control.actor ((j.readControl y t).side d)).toCell) d
    rw [same]
    exact bond
  · change ((j.readControl y t).side d).2.kind = _
    rw [same]
    exact two
  · change commonOn (j.occupant y t) ((j.readControl y t).side d).2.repair.toCell
    rw [same]
    refine common_on (Thirteen.link_facts _ _ _ bond).1 one.2 ?_
    rw [show near j.A y d = _ from eq]
    exact (seen _ s t ⟨date.1,le_rfl⟩).2
  change serene ((j.readControl y t).side d).2.repair.toCell
  rw [same]
  have rest := q.quiet l s.1 ((cover l s.1 s.2).2.1) t date (q.standing cover s date seen)
  rw [show near j.A y d = _ from eq]
  exact rest
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
