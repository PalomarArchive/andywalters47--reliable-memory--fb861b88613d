module

public import Gacs.Paper.Time19.PressureInbound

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

theorem sameFacing {s : Level} {u v : Cell s} {r : Bool}
    (h : u.addr.val = v.addr.val) (f : outward u r) : outward v r := by
  unfold outward at f ⊢
  rw [h] at f
  exact f

theorem closer.carry (old : closer e c i k r q) (seed : Seeded)
    (early : q ≤ t) (cap : t ≤ e.stop) (clear : steady e c t)
    (was : stands e c i q) (now : stands e c i t) : closer e c i k r t := by
  have age : (col e.j c i.val q).core.val.addr.val = (col e.j c i.val t).core.val.addr.val :=
    was.addr.trans now.addr.symm
  have a := colorStable seed g e c t cap clear i q was early
  have d := colorStable seed g e c t cap clear k q old.2.2.1 early
  exact ⟨sameFacing age old.1,old.2.1,clear.stay seed cap old.2.2.1 early le_rfl,
    a.symm.trans (old.2.2.2.trans d)⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
