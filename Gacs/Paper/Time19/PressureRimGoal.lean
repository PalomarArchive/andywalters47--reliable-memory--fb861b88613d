module

public import Gacs.Paper.Time19.PressureLiveCoin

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
variable {c z : ℤ} {i k : Address e.j.s} {a b q t u : Time} {r : Bool}

structure ContactAt (e : Round g) (c z : ℤ) (i k : Address e.j.s) (r : Bool) (t : Time) : Prop where
  sender : stands e c i t
  target : stands e z k t
  side : Ten.nearSide e.j.M.B (body e.j z k.val) r (body e.j c i.val)
  distinct : c ≠ z

def Uncharged : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ i a, stands e c i a →
    a+530*e.j.s.high ≤ b → ∃ t ∈ Set.Icc a b, ¬charged (atCol e.j c i.val t)

def OuterPort : Prop :=
  Seeded → ∀ g (e : Round g) c z t, Ordered e c t → Ordered e z t →
    ∀ i k r, ContactAt e c z i k r t →
      ((atCol e.j z k.val t).side r).2 = col e.j c i.val t ∧
      (∀ y, stands e z y t → further r y.val k.val) ∧
      (∀ y, stands e c y t → further (!r) y.val i.val) ∧ i.val ≠ k.val + sign r

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
