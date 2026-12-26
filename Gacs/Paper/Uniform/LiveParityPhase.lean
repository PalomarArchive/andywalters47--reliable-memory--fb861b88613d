module

public import Gacs.Paper.Uniform.LiveParityPayload

/-! §§19.1,19.3. A low systematic copy precedes each high
writer. Plain slot separation suffices to keep the old source
and that low output throughout both runs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {k i t : ℕ}


namespace Shape

def phase (a : Shape) (lo : ℕ) := thenJob 1 (place a.src lo) a.program
def duration (a : Shape) := 1+a.length

variable {a : Shape} {x : Trace} {lo : ℕ}

structure Slots (a : Shape) (lo : ℕ) : Prop where
  free : Safe a.src
  safe : Safe a.dst
  apart : a.src ≠ a.dst
  output : Safe lo
  fresh : lo ≠ a.src
  high : lo ≠ a.dst

def Phase (a : Shape) (lo : ℕ) (x : Trace) (t : ℕ) :=
  Plays a.N x t a.duration (a.phase lo)

variable (p : a.Phase lo x t) (u : a.Slots lo)
include p
theorem Phase.rest : a.Run x (t+1) := (split_run p).2

theorem Phase.starts (e : i < a.N) (b : k < Slot.boxes) (h : k ≠ lo) :
    x (t+1) i k = x t i k := by
  have q := (split_run p).1 0 (by decide) i e k b
  rw [place,other _ h,actBit] at q;exact q

include u
theorem Phase.old (e : i < a.N) : x (t+1) i a.src = x t i a.src :=
  p.starts e u.free.1.2 u.fresh.symm

theorem Phase.kept (e : i < a.N) :
    x (t+a.duration) i a.src = x t i a.src := by
  rw [duration,← Nat.add_assoc,released p.rest u.free e (Or.inl u.apart),p.old u e]

theorem Phase.sent (e : i < a.N) :
    x (t+a.duration) i lo = x t i a.src := by
  rw [duration,← Nat.add_assoc,released p.rest u.output e (Or.inl u.high)]
  exact placed (split_run p).1 e u.output.1.2

theorem Phase.unused (e : i < a.N) (b : 8 ≤ a.target i) :
    x (t+a.duration) i a.dst = x t i a.dst := by
  rw [duration,← Nat.add_assoc,released p.rest u.safe e (Or.inr b)]
  exact p.starts e u.safe.1.2 u.high.symm

end Shape


end
end Gacs.Paper.Uniform.Live.Parity

