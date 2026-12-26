module

public import Gacs.Paper.S17.GateEars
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

/-! §17.2. The earlier color and signed distance are actually
repeated by the current freeze update at every eligible read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}


open Control

/-- Direction and magnitude completely determine a directed Frozen value. -/
theorem pin_equal {x y : Pin} {r : Bool} (f : points x r) (g : points y r)
    (e : Fourteen.height x = Fourteen.height y) : x = y := by
  apply Subtype.ext
  unfold Fourteen.height at e
  cases r <;> simp [points] at f g <;> omega

namespace Duel
variable (q : Duel j x k a b)
include q


/-- In the two visible lanes there are no blind signals. -/
theorem emitter (r : Bool) (l : n ≤ 20) (z : t ∈ Set.Icc a b) :
    freezeStep (eye j x k r n t) = propped (lackSide (eye j x k r n t)) (emit (signal j x k r n t)
      (eye j x k r n t).center.2.thawWait) := by
  rw [freezeStep,pinWrite_eq]
  refine congrArg _ ?_
  exact exposed_other _ _ fun d e => e.2 (q.view_sides r (by omega : n ≤ 42) z d).1

/-- A previously authorized origin remains in the same direction
with the same sign after the actual blind-signal priority test. -/
theorem trigger (r : Bool) (v : Ten.Input Control.Gate.Timer)
    (l : rankAt j a 0 ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.eligible (eye j x k r 0 t) v := by
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans rank_after).trans l,le_self_add.trans z⟩
  have now := q.earlier_sign r (by decide : 0 ≤ 20) l time.2
  have see := q.seed r time
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by decide : 0 ≤ 44)).2)
  have again : freezeStep (eye j x k r 0 t) = freshPulse r (resolve j x k a r) := by
    rw [q.emitter r (by decide : 0 ≤ 20) time,Seventeen.starts _ _ see.1 see.2,propped_ne]
    cases r <;> simp [freshPulse,mark,sign]
  refine ⟨life.live t time,?_,?_,r,now.1.1,.inl ⟨now.2,?_,q.supported_tip r (rank_after.trans l) z⟩⟩
  · rw [again]
    apply pin_equal now.1.1
    · cases r <;> norm_num [freshPulse,points,mark,sign]
    · rw [now.2]
      cases r <;> norm_num [freshPulse,Fourteen.height,mark,sign]
  · rw [again]
    exact now.1.2
  exact now.1.2.trans (see.1 r see.2).2.symm

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

