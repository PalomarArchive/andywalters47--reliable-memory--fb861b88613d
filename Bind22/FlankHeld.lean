module

public import Bind22.FlankDawn
public import Bind22.WallAges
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

/-! What the outside of an opening gives by membership alone (`heldFlanks`), without a bound on its ages (`planted`).
A member moves by at most one age step a call, so an outside pitch stays within a known number of steps, on the circle,
of its age before the strike. This is all the band arguments use of its age: that it never is exactly U-2Q. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c t u v x y T : Time} {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v c b)
include q

/-- A flank pitch from b on, up to dusk55: a member at most 6100000 steps on the circle from a safe age. -/
theorem Urgent.flank_round (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (fl : flank (j:=j) r k)
    (by' : b ≤ y) (dd : y ≤ dusk55 j v) :
    member j.A (Seventeen.baseAt j.A e.y k) y ∧
      Safe_w j.s 6100000 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have cb : c ≤ b := le_self_add.trans q.land.near.le
  have cy : c ≤ y := cb.trans by'
  have six : y ≤ v+60000000*j.s.high := dd.trans (stride (by norm_num) v)
  have all := q.held_standing clear fl ⟨cy,six.trans q.room.le⟩ (fun n o w h => seen n o w ⟨h.1,h.2.trans dd⟩)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) b y :=
    ⟨j.ground,by',fun _ h => all.live _ ⟨cb.trans h.1,h.2⟩,fun _ h => all.tests _ ⟨cb.trans h.1,h.2⟩⟩
  have short : y ≤ b+((3038835:ℕ):Time)*j.s.high := by
    refine (dd.trans (add_le_add_left q.land.room _)).trans (le_of_eq ?_)
    push_cast; ring
  have start := q.initial_age ⟨cb,le_rfl⟩ fl.1
  change (spot j (Seventeen.baseAt j.A e.y k) b).age.on+5*j.s.Q < j.s.U at start
  exact ⟨run.live _ ⟨by',le_rfl⟩,_,by omega,(run_round run short).mono (by norm_num)⟩

/-- A flank pitch is never doomed in the last 2Q ages, as long as the outside stands. -/
theorem Urgent.flank_calm (clear : e.nearClear r) (seen : e.heldFlanks r c T) (T6 : T ≤ v+60000000*j.s.high)
    (fl : flank (j:=j) r k) (by' : b ≤ y) (yT : y ≤ T) :
    ¬((j.A.F (j.h (Seventeen.baseAt j.A e.y k) y)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.A.F (j.h (Seventeen.baseAt j.A e.y k) y)).age.val) := by
  have cb : c ≤ b := le_self_add.trans q.land.near.le
  have all := q.held_standing clear fl ⟨cb.trans by',(yT.trans T6).trans q.room.le⟩
    (fun n o w h => seen n o w ⟨h.1,h.2.trans yT⟩)
  have calm := q.run_dry fl.1 all (yT.trans T6)
  have actor := j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) y)
  rintro ⟨doom,old⟩
  exact calm ⟨(congrArg (fun c => c.doomed) actor).trans doom,by
    rw [congrArg (fun c => c.age.val) actor]; exact old⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
