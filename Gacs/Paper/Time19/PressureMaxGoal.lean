module

public import Gacs.Paper.Time19.PressureSurface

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

structure MaxCount (e : Round g) (c : ℤ) (k : Address e.j.s) (u : Time) : Prop
    extends Counting e c k u where
  width : reading e c k u = 5*e.j.s.Q

def EveryPitch : Prop :=
  Seeded → ∀ g (e : Round g) c u, Ordered e c u → ∀ k, MaxCount e c k u →
    ∀ i, stands e c i u ∧ ∀ r, limitAt e c i u r = germEnd e.j.s r

def FromMax : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ i, stands e c i b →
    sizeAt e c i b = 5*e.j.s.Q → ∃ k u, u ≤ b ∧ MaxCount e c k u

def StillMax : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k u, u ≤ b → MaxCount e c k u →
    ∀ i, gGrowing (col e.j c i.val b).core.val →
      sizeAt e c i b = 5*e.j.s.Q ∧ ∀ r, limitAt e c i b r = germEnd e.j.s r

def ThroughMax : Prop :=
  Seeded → ∀ g (e : Round g) c u, Ordered e c u → ∀ k, MaxCount e c k u →
    ∀ b, u ≤ b → b ≤ e.stop → Ordered e c b ∧ ∀ i, stands e c i b

def FullRetained : Prop :=
  Seeded → ∀ g (e : Round g) c u, Ordered e c u → ∀ i, stands e c i u →
    sizeAt e c i u = 5*e.j.s.Q →
    ∀ b, u ≤ b → b ≤ e.stop → Ordered e c b ∧ (∀ i, stands e c i b) ∧
      ∃ k : Address e.j.s, k.val = center e.j.s ∧ sizeAt e c k b = 5*e.j.s.Q

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
