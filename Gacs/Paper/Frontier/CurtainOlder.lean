module

public import Gacs.Paper.Frontier.CurtainRun
public import Gacs.Paper.S17.ColdFace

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
theorem curtainOlder (run : MemberRun j.A x a t)
    (quiet : ∀ w ∈ Set.Ico a t, (j.A.F (j.h x w)).frozen.val = 0)
    (early : ∀ w ∈ Set.Ico a t, (j.A.F (j.h x w)).age.val < j.s.U-1)
    : (j.A.F (j.h x a)).age.val ≤ (j.A.F (j.h x t)).age.val := by
  by_contra wrong
  obtain ⟨b,ab,bt,sw,low,young⟩ := firstExit (x:=x)
    (P:=fun z => (j.A.F (j.h x a)).age.val ≤ (j.A.F z).age.val) j.ground.regular.right j.ground.regular.finite
    run.first le_rfl wrong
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
  exact low (prev.trans (cold_increase (j.physical (atTime j.h v) x _ m) r
    (run.live b ⟨ab.le,bt⟩) ice first))

end Stage
end
end Gacs.Paper.Frontier

