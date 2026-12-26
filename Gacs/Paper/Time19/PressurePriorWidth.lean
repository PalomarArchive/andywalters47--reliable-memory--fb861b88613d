module

public import Gacs.Paper.Time19.PressureEndpointTrace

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

theorem growsWidth (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (later : stands e c i t) (endAt : t ≤ b)
    (prior : stands e c i q) (first : q ≤ t) :
    population (col e.j c i.val q).ends ≤ population (col e.j c i.val t).ends := by
  have h := endpointTrace seed _ _ _ _ cap clear t endAt i later
  have left := (h false).2 q first prior
  have right := (h true).2 q first prior
  simp only [limitAt,further,Bool.false_eq_true,ite_false,ite_true] at left right
  unfold population measureSize
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
