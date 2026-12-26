module

public import Gacs.Paper.S17.RidgeFace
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

/-! §17.2. New Decay on an interior face must come from the side of the damage. -/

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

/-- On a late strike the two oldest rows start at zero load.
A decay mark on their facing member must come from a true inward
contact with strictly positive Healing. A nonneighbor cannot set it. -/
theorem ridge_source {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (bt : b ≤ t) (stop : t ≤ e.v)
    (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    (hot : j.flagged (Nineteen.place j.s e.y k) t = true) :
    ∃ z ∈ Set.Ico a t, let call := j.readControl (Nineteen.place j.s e.y k) z
      ¬anyExposed (Control.read call) ∧ supportsAt (Control.cells call) dir ∧
      0 < ((Control.read call).side dir).healing.val := by
  let y := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have c := (cover _ ext.1 ext.2).2.1
  have ab := (q.live ext.1 c).first
  have all := q.standing cover ext ⟨ab.trans bt,stop⟩ seen
  have run : MemberRun j.A y b t :=
    ⟨j.ground,bt,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨z,w,reason⟩ := q.ridge_flag ext.1 c run short hot
  have past : e.planted r a z :=
    fun n g u d => seen n g u ⟨d.1,d.2.trans w.2.le⟩
  have date : z ∈ Set.Icc a e.v := ⟨w.1,w.2.le.trans stop⟩
  have zero := q.ridge_zero cover ext date past late edge.protected.2.1
  rcases reason with ⟨_,_,bad|⟨mark,bad⟩⟩|⟨calm,h,up⟩
  · change (j.fields.repair (j.h (Nineteen.place j.s e.y k) z)).healing.val = healSpan at bad
    rw [zero] at bad
    exact False.elim (by revert bad;decide)
  · have age := q.ridge_dry cover ext date (w.2.le.trans short) past mark
    change j.s.U-2*j.s.Q < (stateRow j.r j.h e.y z k).age.val at bad
    omega
  have up := up.2
  have fit := q.ridge_pair f cover edge date past calm
  by_cases face : h = dir
  · subst h
    exact ⟨z,w,calm,fit,Nat.zero_lt_of_lt up⟩
  have back : h = !dir := by revert face; cases h <;> cases dir <;> decide
  have locked := q.rear_lock f cover edge (by decide : 0 < delta) date past
  have read := locked.2.1
  rw [show behind k dir 0 = k by simp [behind]] at read
  have quiet := q.ridge_zero cover (edge.ext (by decide : 1 ≤ delta)) date past late
    (edge.recess L R)
  rw [back] at up
  change _ < ((localView j.portal j.h (Nineteen.place j.s e.y k) z).side (!dir)).healing.val at up
  rw [read] at up
  exact False.elim ((Nat.zero_lt_of_lt up).ne' quiet)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
