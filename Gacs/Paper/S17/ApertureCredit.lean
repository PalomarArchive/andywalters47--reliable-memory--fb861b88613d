module

public import Gacs.Paper.S17.ApertureOwners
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

/-! §17.2. Resolve rear eligibility except at a surviving old contact inside the damaged strip. -/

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


/-- To use the crossing, test neither an exterior link, nor a
grant, nor any link with no original member left between it and
the missing target. These are supplied on the actual history. -/
theorem inherited_service {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (later : v+45490*j.s.high ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (edge : e.noThird r v a b (j.warmEnd u r))
    (inside : j.noInterruption e.y (purged j.A u) (j.warmEnd u r) r)
    (requests : e.issuing r u)
    (stock : j.inherited e.y r (purged j.A u) (j.warmEnd u r))
    (meet : j.seams e.y u r) : e.Service r v a b u := by
  have seen := q.held_by_edge f shape short last edge
  have watch := watch_attempt q.hit q.room (le_self_add.trans later) last
  have stays := fun k l h => fun (w : Time) s e m (z : Time) next end' =>
    retained_inside watch inside (k:=k) (v:=w) (t:=z) l h s e m next end'
  have kept := q.ridge_held f (le_trans (by decide) shape.L) (by have := shape.R;omega)
    shape.cover (le_self_add.trans later) last seen stays
  refine ⟨edge,inside,requests,?_,meet⟩
  refine paid_backing f watch kept (q.paid_age f init big later last)
    (le_trans (by decide) shape.L) (after_rounds.trans le_self_add) ?_ stock
  intro k on out t date
  have ab := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
  have at' : a ≤ t :=
    ab.trans (le_self_add.trans (later.trans (le_self_add.trans date.1)))
  have l : flank (j:=j) r k := ⟨by omega,by omega⟩
  have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
  exact ⟨(seen k l _ ⟨at',date.2⟩).1,(seen _ h _ ⟨at',date.2⟩).1,
    q.ridge_joint f shape.cover on out ⟨at',date.2.trans (last.trans q.room.le)⟩
      (fun i c w d => seen i c w ⟨d.1,d.2.trans date.2⟩)⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
