module

public import Gacs.Paper.Time19.PressureLongEcho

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

structure Stamp where
  start : ℕ
  limit : ℕ
  width : ℕ

namespace Stamp
def roll (R a : ℕ) (z : Stamp) :=
  if a = z.limit then Stamp.mk a (a+R*z.width) z.width else z
def gate (z : Stamp) := z.start + (z.limit-z.start)/10
def changed (z : Stamp) (d : ℕ) := {z with width := d}
def later (R a : ℕ) (f : ℕ → ℕ) (z : Stamp) :=
  (if a+2 = z.gate then z.changed (f a) else z).roll R (a+1)
def series (R : ℕ) (f : ℕ → ℕ) : ℕ → Stamp
  | 0 => ⟨0,R,1⟩
  | a+1 => (series R f a).later R a f
end Stamp

def rawStamp {s : Level} (x : Cell s) : Stamp :=
  ⟨x.stageStart.val,x.stageEnd.val,x.size.val⟩
def stamp {s : Level} (x : Cell s) := (rawStamp x).roll s.plan.R x.age.val

def censusAt (e : Round g) (c : ℤ) (i : Address e.j.s) (u : Time) :=
  stands e c i u ∧ datedAge e c i u + 2 = threshold (col e.j c i.val u)

def consistent (e : Round g) (c : ℤ) (t : Time) (f : ℕ → ℕ) :=
  ∀ u ≤ t, ∀ i, censusAt e c i u →
    f (datedAge e c i u) = (report (col e.j c i.val u).ends).val

def records (e : Round g) (c : ℤ) (t : Time) (f : ℕ → ℕ) :=
  ∀ u ≤ t, ∀ i, stands e c i u →
    stamp (col e.j c i.val u).core.val = Stamp.series e.j.s.plan.R f (datedAge e c i u)

def pairedAt (e : Round g) (c : ℤ) (t : Time) :=
  ∀ i k r, stands e c i t → closer e c i k r t → inStep e c i k t

def common (e : Round g) (c : ℤ) (t : Time) :=
  ∃ f, consistent e c t f

def UniformRecord : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ f, consistent e c b f → records e c b f

def PairBefore : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    (∀ u, ⌊u⌋₊ < ⌊b⌋₊ → u ≤ b → ¬atypical e c u) → pairedAt e c b

def SameWidth : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    common e c b → pairedAt e c b → ¬splitSize e c b

def NoEcho : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    common e c b → (∀ u ≤ b, pairedAt e c u) → ¬repeatBit e c b

def Quiet : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    common e c b → pairedAt e c b ∧ ¬atypical e c b

def Common : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b → common e c b

def Direct : Prop :=
  Seeded → ∀ g (e : Round g) y n, affected e y n (↑(n+1:ℕ)) →
    (↑(n+1:ℕ):Time) ≤ e.stop →
    let c := home e.j y (e.j.data y n).core.val.addr
    trailOut e c (↑(n+1:ℕ)) ∨ ∃ i q m, m ≤ n ∧ StartLoss e c i q m ∧
      ∃ u ≤ q, q < u+4*e.j.s.high ∧ rival (atCol e.j c i.val u)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
