module

public import Gacs.Paper.Time19.PressureBirthClock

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
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}
theorem layerMoves {x y : Cell s} {r : Bool} (head : Thirteen.ahead x y)
    (prior : Thirteen.layer x y) :
    (y.age.val < s.U-1 → siblings (plus y) x r → (plus y).age.val ≤ x.age.val) ∧
    (x.age.val < s.U-1 → siblings (plus x) y (!r) → (plus x).age.val ≤ y.age.val+1) := by
  have deep : 4 ≤ s.U := by have h := (stages s).1; unfold Level.U;omega
  have x₀ : centerDist (plus x) = centerDist x := rfl
  have y₀ : centerDist (plus y) = centerDist y := rfl
  unfold Thirteen.ahead at head
  unfold Thirteen.layer at prior
  constructor
  · intro ready linked
    have time := (link_facts _ _ _ linked).1
    have a := (plus_age ready).1
    simp only [consistentTime,common,straddle,Thirteen.ahead,Thirteen.layer,cutPair,y₀] at time
    omega
  intro ready linked
  have time := (link_facts _ _ _ linked).1
  have a := (plus_age ready).1
  simp only [consistentTime,common,straddle,Thirteen.ahead,Thirteen.layer,cutPair,x₀] at time
  omega

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
