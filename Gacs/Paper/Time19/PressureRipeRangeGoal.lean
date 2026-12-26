module

public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Lift21.Scored
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Time19.Funded

@[expose] public section

/- The clock-price lemmas do not use the conditional launch of a full
germ. That route must pay for remaining service before using the new
controller at a late germ. No assumption about that launch is used here. -/

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i k : ℕ} {d : Bool}
variable {s : Level}

/-- The ordinary age budget, including a reserve for the inward
and outward readiness sweeps and the last actual transfer. -/
def horizon (e : Round g) :=
  e.stop + ((132*e.j.s.U+10000*e.j.s.Q:ℕ):Time)*e.j.s.high

def farBand (s : Level) (x c : ℤ) (n : ℕ) :=
  |c-x| + (n:ℤ)*big s.plan s.n ≤ 1900*big s.plan s.n

def launchCost (s : Level) := ((p₁*(s.U-1):ℕ):Time)*s.low

def slice (s : Level) := ((s.compute-1:ℕ):Time)*s.low
def balanceAt (s : Level) (n : ℕ) := min ((n:Time)*slice s) (4*launchCost s)

/-- Work already invested in the current true germ age. -/
def ticksAt (z : D s) := p₁*z.core.val.age.val + (p₁-z.marchWait.val)

def otherLive (z : D s) := z.kind.live ∧ z.kind ≠ Kind.germ

def bandAt (e : Round g) (c : ℤ) (n : ℕ) (t : Time) :=
  ∀ i : Address e.j.s, (col e.j c i.val t).core.val.addr = i →
    otherLive (col e.j c i.val t) →
    balanceAt e.j.s n + ((col e.j c i.val t).core.val.age.val:Time)*e.j.s.low ≤ 4*t

def WideBudget : Prop :=
  Seeded → ∀ g (e : Round g), horizon e + 900000000001*e.j.s.high ≤ byFinish (installed g).plan e.j.n ∧
    4*horizon e ≤ 4*launchCost e.j.s + slice e.j.s ∧
    balanceAt e.j.s 1700 = 4*launchCost e.j.s

/-- An origin can move by at most one upper width in a single
successful non-germ Finish. Moving outward one band spends one slice. -/
def BandGoal : Prop :=
  Seeded → ∀ g (e : Round g) c n, farBand e.j.s e.x c n →
    ∀ t ≤ byFinish (installed g).plan e.j.n,
    4*t ≤ balanceAt e.j.s n + slice e.j.s → bandAt e c n t

def FreshAge : Prop :=
  Seeded → ∀ g (e : Round g) c, |c-e.x| ≤ 200*big (installed g).plan e.j.n →
    ∀ t ≤ horizon e, ∀ i : Address e.j.s, (col e.j c i.val t).core.val.addr = i →
    otherLive (col e.j c i.val t) →
    4*launchCost e.j.s + ((col e.j c i.val t).core.val.age.val:Time)*e.j.s.low ≤ 4*t ∧
    (col e.j c i.val t).core.val.age.val < e.j.s.compute

end
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
