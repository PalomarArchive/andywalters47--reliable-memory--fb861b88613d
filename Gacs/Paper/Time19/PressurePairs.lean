module

public import Gacs.Paper.Time19.PressureMarchPair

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

def inStep (e : Round g) (c : ℤ) (i k : Address e.j.s) (q : Time) :=
  Thirteen.layer (col e.j c k.val q).core.val (col e.j c i.val q).core.val

theorem closer.distance (close : closer e c i k r q) (st : stands e c i q) :
    Thirteen.ahead (col e.j c k.val q).core.val (col e.j c i.val q).core.val := by
  exact inwardAhead close.1 (by rw [st.addr,close.2.2.1.addr]; exact close.2.1)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
