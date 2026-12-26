module

public import Gacs.Paper.Frontier.RainGlassRail

/-! Between each bank completion and the last tally all later physical writes preserve that bank. Two correctly timed passes suffice for the output. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}

abbrev finishAge (s : Level) := Rain.base s + 1600*s.Q
abbrev printAt (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (i : ℕ) :=
  face (a:=a) j o u v₀ i (finishAge j.s)

def LastGoal : Prop :=
  ∀ (s : Level) (m : ℕ), Rain.base s ≤ m → m < Rain.verdict s →
    ∃ l : Fin 3, ∃ k < 512*s.Q, m = Rain.turn s l + k

def StorageGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ l : Fin 3, ∀ t ∈ Set.Icc u v₀,
    Rain.verdict j.s ≤ tickAt j (pitch j o i) t →
    tickAt j (pitch j o i) t < finishAge j.s →
    Ballot.Running j.s l (board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration i)
      (tapeAt (a:=a) j o i t)

def Two (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) :=
  ∃ l m : Fin 3, l ≠ m ∧ fine (a:=a) j o u v₀ l ∧ fine (a:=a) j o u v₀ m

def PrintedGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → Two (a:=a) j o u v₀ →
    ∀ (h : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
    let i := Scalar.index j.s h.val k.val
    let t := printAt (a:=a) j o u v₀ i
    Enter (a:=a) j o u v₀ i (finishAge j.s) t ∧
    tapeAt (a:=a) j o i t (Slot.box Slot.util (Scalar.rail j.s h)) =
      Ribbon.symbols j.s a.scale (asleep j.s (inkAt j o v₀)) h k

end
end Gacs.Paper.Frontier.Cradle.Glass

