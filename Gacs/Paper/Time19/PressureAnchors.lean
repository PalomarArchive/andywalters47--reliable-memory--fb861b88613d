module

public import Gacs.Paper.Time19.VisibleVisit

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

namespace Anchor
variable (p : Design) (n : ℕ) (w : Sample p.base) (c : ℤ)

/-- A proof marker, read directly from the visible letters. -/
def here (k : ℕ) (y : ℤ) :=
  (p.germ n (p.history n w y k)).kind ≠ .vac

def link (k : ℕ) (y : ℤ) :=
  |y-c| ≤ 4*big p.plan n + 9*B p.plan.R n ∧
    here p n w k y ∧ here p n w k (y+B p.plan.R n)

def chosen (t : Time) (y : ℤ) :=
  ∃ k : ℕ, (k:Time) ≤ t ∧ FirstHit (link p n w c) k y

def close (k : ℕ) (y : ℤ) :=
  ∃ z, y+2*B p.plan.R n ≤ z ∧ z < y+3*B p.plan.R n ∧
    here p n w k z ∧ (z = y+2*B p.plan.R n ∨ here p n w k (z+B p.plan.R n))

def backed (t : Time) :=
  ∃ k : ℕ, (k:Time) ≤ t ∧ ∃ y, chosen p n w c k y ∧ close p n w k y

def rank (t : Time) :=
  if backed p n w c t then 3 else if ∃ y, chosen p n w c t y then 2 else 1

def pick (t : Time) (y : ℤ) :=
  if ∃ z, chosen p n w c t z then chosen p n w c t y
  else |y-c| ≤ 4*big p.plan n + 2*B p.plan.R n

end Anchor
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
