module

public import Gacs.Paper.S17.RidgeGrant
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

/-! §17.2. A second exterior loss needs a genuine grant to the nearer site. -/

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
variable {dir : Bool}

/-- A positive observed load on a paired port belongs
to the physical neighbor at exactly one pitch. -/
theorem loaded_port (p : supportsAt (Control.cells (j.readControl x t)) dir)
    (z : 0 < ((Control.read (j.readControl x t)).side dir).healing.val) :
    0 < (j.fields.repair (j.h (near j.A x dir) t)).healing.val := by
  let u := Fields.nearby (A:=j.A) x t
  have adj : (ports j.M.L u).adjacent dir = true := p.1.1
  simp only [ports] at adj
  split at adj
  · rename_i present
    have eq : (ports j.M.L u).side dir = j.h (near j.A x dir) t :=
      (unchanged j.M.L u dir present.1 present.2).1.trans
        (contactSite (A:=j.A) (x:=x) (t:=t) (j:=dir) adj)
    rw [←eq]
    exact z
  contradiction

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- The earlier contact triggering a second exterior death
cannot be a damaged relic. It descends from an actual passive
member grant, and survives continuously through the contact. -/
theorem breach_rebuilt (f : funded j.s) (late : e.u+800000000020*j.s.high ≤ v)
    (on : m < j.s.Q) (ok : ¬e.scar m) (inside : recessed j.s 44 m)
    (side : near j.A (Nineteen.place j.s e.y k) dir = Nineteen.place j.s e.y m)
    (stop : t ≤ e.v) (hit : e.breach k dir a b t) :
    ∃ z < t, (j.readControl (Nineteen.place j.s e.y k) z).adjacent dir ∧
      ∃ u w g, b < u ∧ Restored j.A (Nineteen.place j.s e.y m) g u w z := by
  obtain ⟨h,_,act,_,_,_,_,_,_,z,dates,_,paired,high⟩ := hit
  have bill := loaded_port (j:=j) paired high
  rw [side] at bill
  have later : b < z := by
    by_contra! old
    have low := e.pre_reset q.land q.prefixRow late inside ⟨dates.1,old⟩
    exact bill.ne' low.1
  have end' := dates.2.trans act.before
  refine ⟨z,end',paired.1.1,?_⟩
  have g := q.live on ok
  have ready : j.M.P.upper ≤ b := by
    have d := q.land.near
    rw [two_mul] at d
    exact le_self_add.trans (le_add_self.trans d.le)
  have safe := e.pre_reset q.land q.prefixRow late inside ⟨g.first,le_rfl⟩
  exact loaded_grant (j:=j) f ready (g.live _ ⟨g.first,le_rfl⟩) safe.1 later.le
    (fun _ d => q.tested on ok (g.first.trans d.1) (d.2.trans (end'.le.trans stop))) bill
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
