module

public import Gacs.Paper.Time19.PressurePairAges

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

def splitSize (e : Round g) (c : ℤ) (t : Time) :=
  ∃ i k r, stands e c i t ∧ closer e c i k r t ∧
    let a := (col e.j c i.val t).core.val
    let d := (col e.j c k.val t).core.val
    gGrowing a ∧ gGrowing d ∧ a.size ≠ d.size

def flag (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  (col e.j c i.val t).core.val.dominant

def flicker (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  ∃ u < t, t < u+2*e.j.s.high ∧ stands e c i u ∧ flag e c i u ≠ flag e c i t

def repeatBit (e : Round g) (c : ℤ) (t : Time) :=
  ∃ i u, stands e c i t ∧ u+2*e.j.s.high ≤ t ∧ t < u+4*e.j.s.high ∧
    stands e c i u ∧ flicker e c i u ∧ flicker e c i t

def atypical (e : Round g) (c : ℤ) (t : Time) :=
  splitSize e c t ∨ repeatBit e c t

def Probe (e : Round g) (c : ℤ) (i : Address e.j.s) (t u : Time) :=
  stands e c i u ∧ u+2*e.j.s.high ≤ t ∧ t < u+4*e.j.s.high

def MarchBack : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ i : Address e.j.s, stands e c i b →
    (col e.j c i.val b).marchWait.val = 1 → mayMarch (cells (atCol e.j c i.val b)) →
    ∃ u, Probe e c i b u ∧ mayMarch (cells (atCol e.j c i.val u)) ∧
      datedAge e c i u = datedAge e c i b

def TimerBack : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ i : Address e.j.s, stands e c i b → timerOut (atCol e.j c i.val b) = none →
    ∃ u, Probe e c i b u ∧ charged (atCol e.j c i.val u)

def SplitCause : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ¬splitSize e c b → ∀ i k r, stands e c i b → closer e c i k r b → earlierPair e c i k r b →
      ¬gAgree (col e.j c i.val b).core.val (col e.j c k.val b).core.val →
        flicker e c k b

def RobustPair : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    (∀ t ≤ b, ¬atypical e c t) →
    ∀ i k r, stands e c i b → closer e c i k r b → inStep e c i k b

def Serious : Prop :=
  Seeded → ∀ g (e : Round g) y n, affected e y n (↑(n+1:ℕ)) →
    (↑(n+1:ℕ):Time) ≤ e.stop →
    let c := home e.j y (e.j.data y n).core.val.addr
    trailOut e c (↑(n+1:ℕ)) ∨ ∃ i q m, m ≤ n ∧ StartLoss e c i q m ∧
      ((∃ u ≤ q, q < u+4*e.j.s.high ∧ rival (atCol e.j c i.val u)) ∨
       ∃ t ≤ q, atypical e c t)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
