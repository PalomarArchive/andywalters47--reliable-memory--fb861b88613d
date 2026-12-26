module

public import Gacs.Paper.Time19.PressureMinTime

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

def phaseTag (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  stamp (col e.j c i.val t).core.val

structure Rise (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) : Prop where
  live : stands e c i t
  mid : i.val = center e.j.s
  atStart : (col e.j c i.val t).core.val.age = (col e.j c i.val t).core.val.stageStart
  room : datedAge e c i t < (col e.j c i.val t).core.val.stageEnd.val
  count : (col e.j c i.val t).marchWait.val = p₁-1
  changed : switch e.j.h (body e.j c i.val) t

def Meter : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k : Address e.j.s, k.val = center e.j.s →
    stands e c k b → ∀ A, 0 < A → A ≤ datedAge e c k b →
      ∃ q ≤ b, switch e.j.h (body e.j c k.val) q ∧ stands e c k q ∧
        datedAge e c k q = A ∧ (col e.j c k.val q).marchWait.val = p₁

def NextRise : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k : Address e.j.s, k.val = center e.j.s →
    ∀ a ≤ b, stands e c k a → (phaseTag e c k a).limit < datedAge e c k b →
      ∃ n : ℕ, a < n ∧ (n:Time) ≤ b ∧ Rise e c k n ∧
        datedAge e c k n = (phaseTag e c k a).limit

def LaterRise : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k a,
    Rise e c k a → a < b → Rise e c k b → (phaseTag e c k a).limit ≤ datedAge e c k b

def LiveCoin : Prop :=
  ∀ g (e : Round g) c (k : Address e.j.s) (n : ℕ), k.val = center e.j.s →
    stands e c k n → stands e c k (↑(n-1:ℕ)) → 0 < n →
      (coin (installed g) e.j.n e.j.w (body e.j c k.val) (n+delay (installed g).plan e.j.n) ↔
        Rise e c k n)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
