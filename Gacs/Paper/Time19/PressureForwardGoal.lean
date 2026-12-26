module

public import Gacs.Paper.Time19.PressureEngagedStill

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

def headroom (x : Stamp) (R : ℕ) := R*x.width ≤ 3*(x.limit - x.start)

def almost {s : Level} (x : Cell s) :=
  x.age.val+1 < x.stageEnd.val ∧ x.age.val+1 = x.stageStart.val + s.plan.R*x.size.val/10

def jam (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  ∃ k, stands e c k t ∧
    ((drift e.j.s k + 1 = drift e.j.s i ∧ datedAge e c k t = datedAge e c i t) ∨
      (drift e.j.s k = drift e.j.s i + 1 ∧ datedAge e c k t + 1 = datedAge e c i t))

def liveIndices (e : Round g) (c : ℤ) (t : Time) :=
  (Finset.Ico (-(2*(e.j.s.Q:ℤ))) (3*(e.j.s.Q:ℤ))).filter fun z =>
    ∃ i : Address e.j.s, i.val = z ∧ stands e c i t

def effort (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  p₁*datedAge e c i t + Seventeen.linkPrice * drift e.j.s i +
    (p₁ - (col e.j c i.val t).marchWait.val) + p₁*(liveIndices e c t).card

def Header : Prop :=
  Seeded → ∀ g (e : Round g) c t, Ordered e c t → ∀ i, stands e c i t →
    headroom (stamp (col e.j c i.val t).core.val) e.j.s.plan.R

def FirstGrow : Prop :=
  Seeded → ∀ g (e : Round g) c t, Ordered e c t → ∀ i, stands e c i t →
    almost (col e.j c i.val t).core.val →
    ∃ k : Address e.j.s, k.val = center e.j.s ∧ stands e c k t ∧
      rawStamp (col e.j c k.val t).core.val = rawStamp (col e.j c i.val t).core.val ∧
      flag e c i t = flag e c k t

def GenuineJam : Prop :=
  Seeded → ∀ g (e : Round g) c t, Ordered e c t → ∀ i, stands e c i t →
    (col e.j c i.val t).marchWait.val ≤ Seventeen.pause →
    ¬mayMarch (cells (atCol e.j c i.val t)) → jam e c i t

def EffortFloor : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k : Address e.j.s, k.val = center e.j.s →
    ∀ a ≤ b, stands e c k a → ∀ i, stands e c i b →
    b + ageTime e.j.s (datedAge e c k a) ≤
      a + ((effort e c i b + p₁ + 1:ℕ):Time) * e.j.s.high

def LeadTime : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k : Address e.j.s, k.val = center e.j.s →
    ∀ a ≤ b, stands e c k a →
      b ≤ a + ageTime e.j.s (datedAge e c k b - datedAge e c k a) +
        ageTime e.j.s (2*sizeAt e c k b+4)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
