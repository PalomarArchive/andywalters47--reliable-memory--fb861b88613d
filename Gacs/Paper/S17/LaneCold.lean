module

public import Gacs.Paper.S17.BeamGuard
public import Gacs.Paper.S17.ColdFace

/-! §16.4 → §20.2. The central column thaws on a supported segment. It cannot return to an early age before the first high reading. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A clip at either end of a cold member column is allowed.
The last call reads a cold value even when begun before a. -/
theorem cold_stays (run : MemberRun j.A x a t)
    (quiet : ∀ w ∈ Set.Ico a t, (j.A.F (j.h x w)).frozen.val = 0)
    (early : ∀ w ∈ Set.Ico a t, (j.A.F (j.h x w)).age.val < j.s.U-1)
    (start : Twelve.reach < (j.A.F (j.h x a)).age.val) :
    Twelve.reach < (j.A.F (j.h x t)).age.val := by
  by_contra wrong
  obtain ⟨b,ab,bt,sw,low,young⟩ := firstExit (x:=x)
    (P:=fun z => Twelve.reach < (j.A.F z).age.val) j.ground.regular.right j.ground.regular.finite
    run.first start wrong
  obtain ⟨u,seen,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt ab) sw
  let z := max a u
  have zb : z < b := max_lt ab step.1
  have zt : z ∈ Set.Ico a t := ⟨le_max_left _ _,zb.trans_le bt⟩
  have same := throughout j.ground.regular.right step (le_max_right a u) zb
  have old := run.active ⟨zt.1,zt.2.le⟩
  rw [same] at old
  obtain ⟨v,_,_,_,eq,m⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite seen step (j.ground.letters _ old).1 (run.tests b ⟨ab.le,bt⟩)
  have zv : j.h x z = j.h x v := same.trans eq.symm
  have r := run.live z ⟨zt.1,zt.2.le⟩
  have prev := young z zt.1 zb
  have ice := quiet z zt
  have first := early z zt
  unfold member at r
  rw [zv] at ice first
  change j.A.h x z = j.A.h x v at zv
  rw [zv] at r prev
  exact low (prev.trans_le (cold_increase (j.physical (atTime j.h v) x _ m) r
    (run.live b ⟨ab.le,bt⟩) ice first))

namespace Closed
variable {j} (e : j.Closed) {side : Bool}

/-- Every uninterrupted successful segment supplies an actual
member run at the center, with both pulse directions thawed
from the point the 63 charged links have had time to clear. -/
theorem cold_lane (quiet : e.free side) (date : e.beginWatch ≤ a)
    (end' : b+3*j.M.P.upper ≤ e.v) (order : a ≤ b)
    (run : ∀ t ∈ Set.Icc a b, e.Beam side t) :
    MemberRun j.A (e.lane side) a b ∧
      ∀ t ∈ Set.Ico (j.pinTime a Twelve.reach) b, (j.A.F (j.h (e.lane side) t)).frozen.val = 0 := by
  have every (dir : Bool) (i : ℕ) (k : i < Twelve.reach) :
      MemberRun j.A (e.ray side dir i) a b :=
    ⟨j.ground,order,fun t h => (run t h).cells dir i k.le,
      fun _ h => e.guard_ray quiet date end' k.le h⟩
  constructor
  · rw [←e.ray_zero side false]
    exact every false 0 (by decide)
  intro t stamp
  have freed (dir : Bool) :
      ¬shortPin dir Twelve.reach (j.A.F (j.h (e.lane side) t)).frozen := by
    rw [←e.ray_zero side dir]
    exact j.rear_empty (e.ray side dir) stamp.1
      (fun i k => (every dir i k).during le_rfl (le_self_add.trans stamp.1) stamp.2.le)
      (fun i _ => e.ray_next side dir i)
      (fun i k w l => (run w ⟨l.1,l.2.trans stamp.2.le⟩).bonds dir i k)
  exact Stage.thaw (freed false) (freed true)

end Closed
end Stage

end
end Gacs.Paper.Frontier
