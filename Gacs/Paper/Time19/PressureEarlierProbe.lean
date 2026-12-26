module

public import Gacs.Paper.Time19.PressureRewind

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem marchBack : MarchBack := by
  intro seed g e c b cap clear i st count ready
  refine rewind seed cap clear st (fun u =>
    mayMarch (cells (atCol e.j c i.val u)) ∧ datedAge e c i u = datedAge e c i b)
    (fun d => d.marchWait.val) ⟨ready,rfl⟩ count ?_
  intro t prior u _ now active little present act
  obtain ⟨was,ok,paid,same⟩ := marchOld act present active.on little
    (earlyClock seed (clear i t prior active).1 (prior.trans cap) active.on)
  exact ⟨was,⟨ok,(congrArg Fin.val same).trans now.2⟩,paid⟩

theorem timerDue {s : Level} {v : Input (Control.S s)} (lost : timerOut v = none) :
    charged v ∧ Fourteen.left v.center.2.death = 1 := by
  unfold timerOut at lost
  split at lost
  · exact ⟨by assumption,(Fourteen.last _ (by decide)).1.mp lost⟩
  contradiction

theorem timerBack : TimerBack := by
  intro seed g e c b cap clear i st loss
  obtain ⟨now,left⟩ := timerDue loss
  refine rewind seed cap clear st (fun u => charged (atCol e.j c i.val u))
    (fun d => Fourteen.left d.death) now left ?_
  intro t _ u _ _ active little present act
  exact timerOld act present active.on little

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
