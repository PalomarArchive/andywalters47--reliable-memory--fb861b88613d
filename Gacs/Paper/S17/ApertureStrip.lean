module

public import Gacs.Paper.S17.ApertureFrame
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

/-! §17.2. Construct every retained prefix of the rising opening from the two exterior faces. -/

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

variable {u : Time}
variable (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (later : v+45490*j.s.high ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a t)
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u))

include f init big shape later short last seen empty

/-- Before a first true loss the fencing observations,
the clocks at the old lips and the real controls all supply
the tested prefix in which every grant is protected. -/
theorem strip_until (date : t ∈ Set.Icc (purged j.A u) (j.warmEnd u r))
    (steady : Chain.stays j e.y r (purged j.A u) t) :
    Chain.StripOn j e.y r (purged j.A u) t := by
  have vu : v ≤ u := le_self_add.trans later
  have watch := watch_attempt q.hit q.room vu last
  have earlier {z} (d : z ≤ t) : e.planted r a z :=
    fun i c w e => seen i c w ⟨e.1,e.2.trans d⟩
  have front := q.ridge_held f (le_trans (by decide) shape.L) (by have := shape.R;omega)
    shape.cover vu (date.2.trans last) seen steady
  have bt : b ≤ purged j.A u := q.land.drySide.le.trans (vu.trans le_self_add)
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  refine ⟨shape.L,shape.R,fun n g => (watch n g).narrow le_rfl date.2,front,
    fun n l h z e zt => q.paid_age f init big later last n l h z e (zt.trans date.2),
    empty,?_,?_,q.core.size,?_,?_⟩
  · intro k on out w d
    have aw := ab.trans (bt.trans d.1)
    have stop := d.2
    have l : flank (j:=j) r k := ⟨by omega,by omega⟩
    have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
    exact ⟨(seen k l _ ⟨aw,stop⟩).1,(seen _ h _ ⟨aw,stop⟩).1,
      q.ridge_joint f shape.cover on out ⟨aw,stop.trans (date.2.trans (last.trans q.room.le))⟩ (earlier stop)⟩
  · intro k outer w d
    have bw := bt.trans d.1
    have stop := d.2
    have z := earlier stop
    have day := And.intro (ab.trans bw) (stop.trans (date.2.trans (last.trans q.room.le)))
    have run := q.standing shape.cover outer.1 day z
    exact ⟨q.above_delta outer.1.1 (shape.cover _ outer.1.1 outer.1.2).2.1
        (run.during ab bw le_rfl) (stop.trans (date.2.trans short)) (shape.rise _ outer),
      q.ridge_young shape.cover outer.1 day (stop.trans (date.2.trans short)) z⟩
  · exact date.2.trans (short.trans (add_le_add_left bt _))
  intro k outer w near stop
  have one : j.s.high ≤ 45490*j.s.high := le_mul_of_one_le_left zero_le (by norm_num)
  have vw : v ≤ w := by
    apply le_of_add_le_add_right (a:=j.s.high)
    exact ((add_le_add_right one v).trans (later.trans le_self_add)).trans near.le
  exact q.ridge_room shape.cover outer.1
    ⟨ab.trans ((q.land.drySide.le).trans vw),stop.trans (date.2.trans (last.trans q.room.le))⟩
    (stop.trans (date.2.trans short)) (earlier stop)
omit seen empty in
/-- Restrict the full service window to each earlier tested prefix. -/
theorem prefix_strip (seen₀ : e.planted r a (j.warmEnd u r))
    (empty₀ : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u))
    (date : t ∈ Set.Icc (purged j.A u) (j.warmEnd u r))
    (steady : Chain.stays j e.y r (purged j.A u) t) :
    Chain.StripOn j e.y r (purged j.A u) t :=
  q.strip_until f init big shape later short last
    (fun i c w e => seen₀ i c w ⟨e.1,e.2.trans date.2⟩) empty₀ date steady
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
