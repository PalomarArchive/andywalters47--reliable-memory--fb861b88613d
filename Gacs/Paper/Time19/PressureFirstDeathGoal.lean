module

public import Gacs.Paper.Time19.PressurePriorWidth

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

def closer (e : Round g) (c : ℤ) (i k : Address e.j.s) (r : Bool) (t : Time) :=
  outward (col e.j c i.val t).core.val (!r) ∧ k.val = i.val + sign r ∧
    stands e c k t ∧
    (col e.j c i.val t).core.val.color = (col e.j c k.val t).core.val.color

def conflict (e : Round g) (c : ℤ) (i : Address e.j.s) (q : Time) :=
  ∃ k r, closer e c i k r q ∧
    let a := (col e.j c i.val q).core.val
    let d := (col e.j c k.val q).core.val
    (¬Thirteen.layer d a ∨
      (gGrowing a ∧ gGrowing d ∧ (a.size ≠ d.size ∨ a.dominant ≠ d.dominant)))

def trailOut (e : Round g) (c : ℤ) (t : Time) :=
  ∃ (i : Address e.j.s) (q : Time), q ≤ t ∧ stands e c i q ∧
    ¬near (installed g).plan e.j.n e.x (body e.j c i.val)

structure StartLoss (e : Round g) (c : ℤ) (i : Address e.j.s) (q : Time) (m : ℕ) : Prop where
  base : steady e c q
  first : steady e c m
  before : q < (↑(m+1:ℕ):Time)
  old : stands e c i q
  same : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) m
  step : Follows (atCol e.j c i.val q) (col e.j c i.val (↑(m+1:ℕ)))
  exit : timerOut (atCol e.j c i.val q) = none

def ColorStable : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ (i : Address e.j.s) (u : Time), stands e c i u → u ≤ b →
      (col e.j c i.val u).core.val.color = (col e.j c i.val b).core.val.color

def Lineage : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ i : Address e.j.s, stands e c i b → i.val ≠ center e.j.s → ∃ k r, closer e c i k r b

def FirstDeath : Prop :=
  Seeded → ∀ g (e : Round g) y n, affected e y n (↑(n+1:ℕ)) →
    (↑(n+1:ℕ):Time) ≤ e.stop →
    let c := home e.j y (e.j.data y n).core.val.addr
    trailOut e c (↑(n+1:ℕ)) ∨ ∃ i q m, m ≤ n ∧ StartLoss e c i q m ∧
      (rival (atCol e.j c i.val q) ∨ conflict e c i q)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
