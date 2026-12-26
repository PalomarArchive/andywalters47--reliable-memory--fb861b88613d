module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.CallerAdvance

/-! §19.11. The four active registers on the real lower trace
advance with the projected local schedule. Both old and new states
are read through the installed bus. No synchronous calls are assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)
variable (on : i < j.s.Q)

open Live.Caller.Panel
open Live.Systematic

def trace (i : ℕ) (bit : Bool) (y : j.L.S) :=
  Same ⟨j.s,i,305⟩ (height a j y) bit (bank a.frame j.n y).narrow

theorem starts : due j.s j.s.process :=
  ⟨le_rfl,le_self_add.trans (dueDate a j).1⟩

include ray on

theorem atStart : trace a j i (captured a j o u b i) (point a j o u b i j.s.process) := by
  have h : height a j (point a j o u b i j.s.process) = j.s.process :=
    (entry a j ray on (starts a j)).atAge
  unfold trace
  rw [h]
  exact Live.Caller.Panel.initial

include awake

end Field

end
end Gacs.Paper.Frontier.Caller

