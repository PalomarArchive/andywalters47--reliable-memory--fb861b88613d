module

public import Gacs.Paper.Time19.PressureSerious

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

structure triple (e : Round g) (c : ℤ) (i : Address e.j.s) (a b t : Time) : Prop where
  ab : a < b
  last : b < t
  first : stands e c i a
  mid : stands e c i b
  top : stands e c i t
  start : flag e c i a ≠ flag e c i b
  finish : flag e c i b ≠ flag e c i t

def tap (e : Round g) (c : ℤ) (i : Address e.j.s) (a : Time) :=
  let d := col e.j c i.val a
  stands e c i a ∧ d.core.val.age = d.core.val.stageStart ∧ d.marchWait.val = p₁-3

def BackTriple : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ t ≤ e.stop, steady e c t → (∀ u ≤ t, ∀ i k r, stands e c i u → closer e c i k r u → inStep e c i k u) →
    ∀ i a b, triple e c i a b t →
      ∃ (k : Address e.j.s) (u v w : Time), k.val = center e.j.s ∧ triple e c k u v w ∧ w ≤ t ∧
        a ≤ u+(drift e.j.s i:Time)*(2*e.j.s.high)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
