module

public import Gacs.Paper.S17.RidgeRenewed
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

/-! §17.2. The later contact alone prevents a fresh recipient's terminal-age escape. -/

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


/-- From first contact to a real death, the restored neighbor's age
cannot reach Finish. No assumption is made about its age before contact
or whether the grant came from the side of the old lip. -/
theorem safe_recipient (f : funded j.s) (cover : e.contained r)
    (ext : flank (j:=j) r k) (g : e.shielded m)
    {dir d : Bool} (side : if dir then m=k+1 else k=m+1)
    (rise : 150003 ≤ (stateRow j.r j.h e.y b k).age.on)
    (stop : t ≤ e.v) (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    {u w z : Time} (later : v+67*j.s.high < u)
    (entry : Restored j.A (Nineteen.place j.s e.y m) d u w z)
    (meet : supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir)
    (zt : z < t) (fin : t ≤ v+60000000*j.s.high)
    (old : ∀ y ∈ Set.Ico w t, member j.A (Nineteen.place j.s e.y m) y)
    (y : Time) (time : y ∈ Set.Ico z t) :
    (j.markAt (Nineteen.place j.s e.y m) y).age.on < j.s.U-1 := by
  let oldSite := Nineteen.place j.s e.y k
  let child := Nineteen.place j.s e.y m
  have step : near j.A oldSite dir = child := by
    cases dir
    · change k=m+1 at side
      subst k
      exact (j.pitch_next _ _).2
    change m=k+1 at side
    subst m
    exact (j.pitch_next _ _).1
  have wu := entry.before
  have wt := entry.ordered.trans_lt zt
  have bw : b ≤ w :=
    q.land.drySide.le.trans (le_self_add.trans (later.le.trans entry.before.le))
  have ab := (q.live g.1 g.2.1).first
  have by₀ := bw.trans (entry.ordered.trans time.1)
  have runs : e.planted r a y := fun h l z v => seen h l z ⟨v.1,v.2.trans time.2.le⟩
  have date : y ∈ Set.Icc a e.v := ⟨ab.trans by₀,time.2.le.trans stop⟩
  have run := q.standing cover ext date runs
  have young := q.ridge_young cover ext date (time.2.le.trans short) runs
  have positive := q.above_zero ext.1 (cover k ext.1 ext.2).2.1
    (run.during ab by₀ le_rfl) (time.2.le.trans short) rise
  have safe := watch_return q.hit q.room (u:=u)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans later.le) fin
  have live : MemberRun j.A child w y := ⟨j.ground,entry.ordered.trans time.1,
    fun _ l => old _ ⟨l.1,l.2.trans_lt time.2⟩,
    fun _ l => q.tested g.1 g.2.1 ((ab.trans bw).trans l.1) (l.2.trans date.2)⟩
  obtain ⟨count,dim⟩ := wake_dates f wt.le (safe m g.1) wu entry.short entry.born
    (old w ⟨le_rfl,wt⟩)
  have locked := seam_locked (r:=dir) (t:=w) f run (by rw [step]; exact live) (q.land.near.le.trans bw)
    (by rw [step]; exact entry.started) (by rw [step]; exact count)
    (by rw [step]; exact dim) ⟨entry.ordered,time.1⟩ meet.1
  have contact := (contact_test (r:=dir) (run.live y ⟨date.1,le_rfl⟩)
    (by rw [step]; exact live.live y ⟨live.first,le_rfl⟩)
    (run.tests _ ⟨date.1,le_rfl⟩)).mp locked
  change siblings (stateRow j.r j.h e.y y k)
    (j.markAt (near j.A oldSite dir) y).toCell dir at contact
  rw [step] at contact
  exact (clock_neighbor contact positive young).1

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
