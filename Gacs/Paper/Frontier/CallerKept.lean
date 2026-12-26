module

public import Gacs.Paper.Frontier.CallerSynthesis

/-! §§19.1,19.11. The final tally reads each candidate exactly as generated. Later active passes cannot replace another pass's destination, even if their parameters or stored orders differ. -/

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

theorem paid (l : Fin 3) : due j.s (settled j.s l) :=
  ready a j _ le_rfl

theorem issued (l : Fin 3) (x : valid j.s i bit) :
    firing j.s l i bit < settled j.s l := by
  let y := Live.Caller.Last.row j.s l
  have h := Live.Caller.Last.budget y i bit x.2
  have r : y.N = j.s.Q := rfl
  change opening j.s l + Live.Caller.Last.date y i bit <
    opening j.s l + 2*j.s.Q + 3*y.duration
  rw [r] at h;omega

variable (on : i < j.s.Q)
include ray awake

end Field

end
end Gacs.Paper.Frontier.Caller

