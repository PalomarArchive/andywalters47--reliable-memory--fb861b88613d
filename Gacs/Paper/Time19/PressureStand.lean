module

public import Gacs.Paper.Time19.PressureSignal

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
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}
namespace Stand
variable (w : Stand j y r L a b) (loc : LocalInput j.trial p.orbit j.n x j.w)
  (pitch : inner p.plan j.n x (donor j y r))
include w loc pitch

end Stand

theorem won.more (w : won j y r a b) (early : u ≤ a) (late : b ≤ v) : won j y r u v := by
  obtain ⟨q,s,k,l,m,n⟩ := w
  exact ⟨q,s,early.trans_lt k,l,m.trans late,n⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
