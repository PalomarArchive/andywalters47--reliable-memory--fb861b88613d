module

public import Gacs.Paper.Uniform.LiveInit

/-! I and J → §19.5. One clean interval of actual old
scalar fields. A sampled switch can run on the same age
again. Silence leaves the old utility unchanged. Only the
active marching reads need their neighbors. No tape letter,
answer, or simulated step is specified by the trace. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

def tape (a : ℕ) := (Table.low Access.Local a).1
def read (x : Sample) := Table.data .center x.blur

def coupling (x : Sample) (f : ℤ → Sample) (i : ℤ) :=
  Table.data .left x.blur = read (f (i-1)) ∧
  Table.data .right x.blur = read (f (i+1))

def length (w : Writer) (z : Sample) (A : ℕ) := (Eval.price w z A).space
def time (w : Writer) (z : Sample) (A : ℕ) := (Eval.price w z A).time

variable {p : Plan} {m : ℕ} (v : Literal p m) (z : Sample) (A : ℕ)

set_option genInjectivity false in
structure Service where
  boot : ℤ → Sample
  row : ℕ → ℤ → Sample
  fire : ℕ → ℤ → Bool
  last : ℕ
  date : ℕ → ℕ
  init : ∀ i, Uniform.closed (length (machine v) z A) i →
    Setting v z (boot i) ∧ Eval.Proper Uniform.device (Eval.Buffer Tips) (boot i) ∧
    Eval.reset (boot i).blur ∧ (Boot.ordinal (boot i) : ℤ) = i ∧
    read (row 0 i) = field (machine v) (boot i)
  slow : ∀ t, t < last → ∀ i, Uniform.closed (length (machine v) z A) i → fire t i = false →
    read (row (t+1) i) = read (row t i)
  fast : ∀ t, t < last → ∀ i, Uniform.closed (length (machine v) z A) i → fire t i = true →
    Eval.Proper Uniform.device (Eval.Buffer Tips) (row t i) ∧ ¬Eval.reset (row t i).blur ∧
    read (row (t+1) i) = field (machine v) (row t i) ∧
    (Eval.running (row t i).blur → coupling (row t i) (row t) i)
  endAt : date (time (machine v) z A) ≤ last
  mono : Monotone date
  visits : ∀ b, b < time (machine v) z A →
    ∀ i, Uniform.inner (length (machine v) z A) i →
    ∃ t, date b ≤ t ∧ t < date (b+1) ∧ fire t i = true ∧ Eval.running (row t i).blur

namespace Service
variable {v z A} (w : Service v z A)

def table : Eval.Display := fun t i => tape (read (w.row (min t w.last) i))

def event (t : ℕ) (i : ℤ) : Option Sample :=
  if t < w.last ∧ w.fire t i = true then some (w.row t i) else none

theorem idle (t : ℕ) (i : ℤ) (h : Uniform.closed (length (machine v) z A) i)
    (e : w.event t i = none) : w.table (t+1) i = w.table t i := by
  by_cases a : t < w.last
  · have q : w.fire t i = false := by simpa [event,a] using e
    rw [table,table,min_eq_left a,min_eq_left a.le,w.slow t a i h q]
  rw [table,table,min_eq_right (by omega),min_eq_right (by omega)]

theorem operation (b : ℕ) (h : b < time (machine v) z A) (i : ℤ)
    (e : Uniform.inner (length (machine v) z A) i) :
    ∃ t x, w.date b ≤ t ∧ t < w.date (b+1) ∧ w.event t i = some x ∧ Eval.running x.blur := by
  obtain ⟨t,l,r,k,g⟩ := w.visits b h i e
  have a : t < w.last := r.trans_le ((w.mono h).trans w.endAt)
  exact ⟨t,_,l,r,ite_eq_left ⟨a,k⟩,g⟩

end Service
end
end Gacs.Paper.Uniform.Live.Desk

