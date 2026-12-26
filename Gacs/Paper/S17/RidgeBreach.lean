module

public import Gacs.Paper.S17.RidgeAge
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

/-! §17.2. Observable face contacts forced by an actual first loss. -/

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
variable {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- A charged failure involves two contrary observations of the
same port along an intact column. An earlier higher sibling and
a later unsheltered death are both recorded at actual dates. -/
def breach (e : j.RecoveryWindow) (k : ℕ) (dir : Bool) (a b w : Time) :=
  let y := Nineteen.place j.s e.y k
  ∃ u ∈ Set.Ioc b w,
    PhysicalRead j.A y u w ∧ ¬member j.A y w ∧
    MemberRun j.A y a u ∧
    (j.readControl y u).center.2.death.dying = true ∧
    (j.readControl y u).center.2.death.wait.val = 1 ∧
    j.flagged y u = true ∧ Control.unsheltered (Control.cells (j.readControl y u)) dir ∧
    ∃ z ∈ Set.Ico a u, let call := j.readControl y z
      ¬anyExposed (Control.read call) ∧ supportsAt (Control.cells call) dir ∧
      0 < ((Control.read call).side dir).healing.val

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The first physical failure of a facing pitch cannot be
charged to an unknown initial timer. Extract the full sequence
of actual guarded observations on the same column. -/
theorem ridge_breach (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (bt : b ≤ t) (stop : t ≤ e.v)
    (short : t ≤ b+100000*j.s.high)
    (seen : ∀ n, flank (j:=j) r n → ∀ y ∈ Set.Ico a t, e.durable n y)
    (lost : ¬member j.A (Nineteen.place j.s e.y k) t) :
    ∃ w ∈ Set.Ioc b t, e.breach k dir a b w := by
  let y := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have side := cover k ext.1 ext.2
  have run := q.live ext.1 side.2.1
  obtain ⟨w,bw,wt,sw,dead,old⟩ := firstExit (x:=y) (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite bt (run.live _ ⟨run.first,le_rfl⟩) lost
  have late₀ : v+67*j.s.high < w := by
    by_contra! soon
    have off : ¬e.earlyPin v b k := fun h => h.1.not_ge
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late)
    exact dead ((q.warm_column f side off).live _ ⟨run.first.trans bw.le,soon⟩)
  have safe := q.tested ext.1 side.2.1 (run.first.trans bw.le) (wt.trans stop)
  obtain ⟨u,act,_⟩ := outgoing (x:=y) bw safe sw (fun _ h => old _ h.1 h.2)
  have margin : b+44*j.s.high < u := by
    apply lt_of_add_lt_add_right (a:=j.s.high)
    rw [add_assoc,show 44*j.s.high+j.s.high=45*j.s.high by ring]
    exact (add_le_add q.land.drySide.le
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans_lt (late₀.trans act.short)
  have bu := lt_of_le_of_lt le_self_add margin
  have ut := act.before.trans_le wt
  have past : e.planted r a u := fun n g z d => seen n g z ⟨d.1,d.2.trans_lt ut⟩
  have charge := q.ridge_departure f cover edge (ut.le.trans stop) (ut.le.trans short) past
    ((add_le_add_left run.first _).trans margin.le) act dead
  have source := q.ridge_source f cover edge L R late bu.le (ut.le.trans stop)
    (ut.le.trans short) past charge.2.2.1
  exact ⟨w,⟨bw,wt⟩,u,⟨bu,act.before.le⟩,act,dead,
    q.standing cover ext ⟨run.first.trans bu.le,ut.le.trans stop⟩ past,
    charge.1,charge.2.1,charge.2.2.1,charge.2.2.2,source⟩
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
