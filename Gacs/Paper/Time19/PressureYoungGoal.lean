module

public import Gacs.Paper.Time19.PressurePersist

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c i : ℤ} {a b t u v : Time}
  {r : Bool} {f : Ends j.s} {k : ℕ}

def anchored (j : Stage p δ) (x c : ℤ) := ∀ i : Address j.s, inner p.plan j.n x (body j c i.val)

def RecentRoot : Prop :=
  ∀ (p : Design) (δ : ℝ) (j : Stage p δ) x c (i : Address j.s) (t : Time),
    j.startBirth → LocalInput j.trial p.orbit j.n x j.w → anchored j x c →
    t ≤ byFinish p.plan j.n + 3*j.s.high → (col j c i.val t).kind = .germ →
    (col j c i.val t).core.val.addr = i →
      ((col j c i.val t).core.val.age.val:Time)*j.s.low ≤ 4*t

def EarlyStop : Prop :=
  ∀ g (e : Round g), e.j.startBirth → 1024 ≤ e.j.s.plan.K →
    4*e.stop < (e.j.s.compute:Time)*e.j.s.low

def BeforeCompute : Prop :=
  ∀ g (e : Round g), e.j.startBirth → 1024 ≤ e.j.s.plan.K →
    ∀ y, near (installed g).plan e.j.n e.x y → ∀ t ≤ e.stop,
      (e.j.data y t).kind = .germ → (e.j.data y t).core.val.age.val < e.j.s.compute

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
