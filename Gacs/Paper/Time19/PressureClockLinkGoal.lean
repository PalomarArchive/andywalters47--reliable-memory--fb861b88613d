module

public import Gacs.Paper.Time19.PressureFirstDeath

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

def datedAge (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  (col e.j c i.val t).core.val.age.val

def lateRead (e : Round g) (c : ℤ) (i : Address e.j.s) (t q : Time) :=
  q < t ∧ t < q+e.j.s.high ∧ e.j.present (body e.j c i.val) q ∧
  Follows (atCol e.j c i.val q) (col e.j c i.val t)

def ShortMarch : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ i : Address e.j.s, ∀ u ≤ b, stands e c i u → b ≤ u+25*e.j.s.high →
      datedAge e c i b ≤ datedAge e c i u + 1

def BirthClock : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ i k r, stands e c i b → closer e c i k r b →
    ∀ t ≤ b, ¬stands e c i t → ∃ u ≤ b, t < u+e.j.s.high ∧ stands e c k u ∧
      datedAge e c k u ≤ datedAge e c i b

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
