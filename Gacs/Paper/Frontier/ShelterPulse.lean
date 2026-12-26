module

public import Gacs.Paper.Frontier.ShelterPulseRead

/-! §19.11. A disturbed staging run needs a consistent bit only.
In the other case all undisturbed passes recover the sampled bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Six
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height Live.Recover
open scoped Classical
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 1100000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
  {s : Level} {r : ℕ}

theorem fixedBit (room : Ribbon.Room s r) {x y : Plane}
    (same : saved s r x = saved s r y) : chosen room x = chosen room y := by
  let i : Ribbon.Index s r := Fin.castLE room (lastPin s)
  exact congrFun (congrFun (congrArg (RS.Wire.decode (n:=checks s) (t:=4)) same)
    (Ribbon.cell i).1) (Ribbon.cell i).2

theorem commonBit : PulseGoal := by
  intro D δ j e h r ok fits X coin dry paid frozen corrected
  by_cases early : risk e (h.ca 2) (h.cb 2)
  · refine ⟨chosen fits (X 0 0),fun n => (n early).elim,?_⟩
    intro k good
    exact (readBack ok fits (paid k good)).trans (fixedBit fits (frozen early k))
  refine ⟨coin,fun _ => rfl,?_⟩
  intro k good
  exact (readBack ok fits (paid k good)).trans (extracted ok fits (corrected early k good))

#print axioms commonBit

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Six
