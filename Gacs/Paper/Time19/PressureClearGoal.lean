module

public import Gacs.Paper.Time19.PressureYoung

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

def below (s : Level) (t : Time) := 4*t < (s.compute:Time)*s.low

def liveAge (s : Level) (d : D s) (t : Time) :=
  d.kind.live → (d.core.val.age.val:Time)*s.low ≤ 4*t

def GuardAges : Prop :=
  ∀ (p : Design) (δ : ℝ) (j : Stage p δ) x c (i : Address j.s) (t : Time),
    j.startBirth → LocalInput j.trial p.orbit j.n x j.w → anchored j x c →
    t ≤ byFinish p.plan j.n + 3*j.s.high → below j.s t →
    (col j c i.val t).core.val.addr = i → liveAge j.s (col j c i.val t) t

def coreGuard (f : Layout) (n : ℕ) (x y : ℤ) := |y-x| ≤ 90*big f n

def NoMembers : Prop :=
  Seeded → ∀ g (e : Round g) y, coreGuard (installed g).plan e.j.n e.x y →
    ∀ t ≤ e.stop, (e.j.data y t).kind.live → (e.j.data y t).kind = .germ

def VisibleGerms : Prop :=
  Seeded → ∀ g (e : Round g) y, near (installed g).plan e.j.n e.x y →
    ∀ t ≤ e.stop, ∀ r, let d := ((sight e.j y t).side r).2
      d.kind.live → d.kind = .germ

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
