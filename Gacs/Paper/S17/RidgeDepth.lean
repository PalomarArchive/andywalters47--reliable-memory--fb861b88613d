module

public import Gacs.Paper.S17.RidgeView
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

/-! §17.2. Genuine Watch depth at a facing position. -/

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

/-- Actual depth writes on each held rear column give the
backing for the full two-sided service window. The rear lends its depth
from the second upper period on. -/
theorem ridge_back {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (stop : t ≤ e.v) (seen : e.planted r a t) :
    Backing j.portal j.h (Nineteen.place j.s e.y k) (!dir) (a+2*j.s.high) t := by
  let line := fun n => Nineteen.place j.s e.y (behind k dir n)
  refine ⟨line,by simp [line,behind],?_⟩
  intro m short
  have h := edge.ext short.le
  have live (u) (l : a ≤ u) (w : u ≤ t) :
      (j.A.F (j.h (line m) u)).kind.live := by
    rw [show (j.A.F (j.h (line m) u)).kind = .member from (seen _ h u ⟨l,w⟩).1]
    trivial
  refine ⟨⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
    fun u l w => (j.ground.letters _ (live u (le_self_add.trans l) w)).1,
    fun u l w => q.tested h.1 (cover _ h.1 h.2).2.1 (le_self_add.trans l) (w.trans stop)⟩,?_⟩
  intro u l w
  have past : e.planted r a u := fun n g z d => seen n g z ⟨d.1,d.2.trans w⟩
  have lock := q.rear_lock f cover edge short ⟨le_self_add.trans l,w.trans stop⟩ past
  exact ⟨lends_of_awake (fun _ => rfl) lock.1 lock.2.1
    (q.rear_awake f cover edge short l (w.trans stop) past),lock.2.1⟩

/-- The true rear cannot trigger Purge. The opposite port
then sees a depth beyond the Purge threshold. -/
theorem ridge_depth {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (stop : t ≤ e.v) (seen : e.planted r a t)
    (late : a+44*j.s.high ≤ t) :
    let y := Nineteen.place j.s e.y k
    let u := j.readControl y t
    supportsAt (Control.cells u) (!dir) ∧ delta < (u.center.2.depth (!dir)).val := by
  have lock := q.rear_lock f cover edge (by decide : 0 < delta)
    ⟨le_self_add.trans late,stop⟩ seen
  have sup := lock.2.2
  rw [show behind k dir 0 = k by simp [behind]] at sup
  have ready : a+2*j.s.high+42*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  exact ⟨sup,(q.ridge_back f cover edge stop seen).deep j.writesFace ready le_rfl⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
