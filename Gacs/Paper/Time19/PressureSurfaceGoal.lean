module

public import Gacs.Paper.Time19.PressureDirect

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

structure Attack (e : Round g) (c : ℤ) (i : Address e.j.s) (u : Time) (r : Bool) : Prop where
  old : stands e c i u
  call : challengedHere (sprouts (atCol e.j c i.val u)) r
  outer : ∀ k, stands e c k u → further r k.val i.val
  endAt : limitAt e c i u r = i.val

def Foreign : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ u ≤ e.stop, steady e c u →
    ∀ i, stands e c i u → rival (atCol e.j c i.val u) → ∃ r, Attack e c i u r

def Surface : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ q ≤ e.stop, steady e c q →
    ∀ i, stands e c i q → timerOut (atCol e.j c i.val q) = none →
      ∃ u ≤ q, q < u+4*e.j.s.high ∧ ∃ r, Attack e c i u r

def ExposedLoss : Prop :=
  Seeded → ∀ g (e : Round g) y n, affected e y n (↑(n+1:ℕ)) →
    (↑(n+1:ℕ):Time) ≤ e.stop →
    let c := home e.j y (e.j.data y n).core.val.addr
    trailOut e c (↑(n+1:ℕ)) ∨ ∃ i q m, m ≤ n ∧ StartLoss e c i q m ∧
      ∃ u ≤ q, q < u+4*e.j.s.high ∧ ∃ r, Attack e c i u r

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
