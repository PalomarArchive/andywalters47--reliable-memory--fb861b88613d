module

public import Gacs.Paper.Time19.PressureNoEcho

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

structure Ordered (e : Round g) (c : ℤ) (b : Time) : Prop where
  cap : b ≤ e.stop
  clear : steady e c b
  rules : ∃ f, records e c b f
  paired : ∀ u ≤ b, pairedAt e c u

structure Counting (e : Round g) (c : ℤ) (k : Address e.j.s) (u : Time) : Prop where
  mid : k.val = center e.j.s
  read : censusAt e c k u

def radius (e : Round g) (c : ℤ) (k : Address e.j.s) (u : Time) :=
  sizeAt e c k u

def backSpan (s : Level) (m : ℕ) := (2*(m:Time)+4)*(2*s.high)

def calmAt (e : Round g) (c : ℤ) (k : Address e.j.s) (u : Time) :=
  ∀ i, stands e c i u → ∀ v ≤ u, u ≤ v+backSpan e.j.s (radius e c k u) →
    stands e c i v ∧ beforeSize (col e.j c i.val v) ∧ ¬gGrowing (col e.j c i.val v).core.val

def recordedAll (e : Round g) (c : ℤ) (u : Time) :=
  ∀ i, stands e c i u → ∀ r j, stands e c j u → further r j.val (limitAt e c i u r)

def followsCount (e : Round g) (c : ℤ) (k : Address e.j.s) (u : Time)
    (i : Address e.j.s) (b : Time) :=
  Counting e c k u ∧ u ≤ b ∧ censusAt e c i b ∧ datedAge e c i b = datedAge e c k u

def OrderedBefore : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    (∀ t ≤ b, ⌊t⌋₊ < ⌊b⌋₊ → common e c t) → Ordered e c b

def CalmAt : Prop :=
  Seeded → ∀ g (e : Round g) c u, Ordered e c u → ∀ k, Counting e c k u → calmAt e c k u

def RecordedAll : Prop :=
  Seeded → ∀ g (e : Round g) c u, Ordered e c u → ∀ k, Counting e c k u → recordedAll e c u

def Already : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b →
    ∀ k u i, followsCount e c k u i b → stands e c i u

def NotOvertaken : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b →
    ∀ k u i, followsCount e c k u i b →
      ∀ j, stands e c j u → ∀ r, limitAt e c j b r = limitAt e c k u r

def ReadSame : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → common e c b

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
