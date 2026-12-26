module

public import Gacs.Paper.Frontier.RainGlassPlaced

/-! Three-age pulse windows and a physical bank. Only the input to an active register has to stay stable. -/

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

abbrev edgeAge (s : Level) (l : Fin 3) (z : ℕ) :=
  Rain.turn s l + (2*s.Q + 3*z)

def StillGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ l z, z < (Ballot.plan j.s l).duration →
    ∀ i < j.s.Q, ∀ k, own k → (Ballot.gate j.s l z i).action k = .keep →
    ∀ t ∈ Set.Icc u v₀, edgeAge j.s l z ≤ tickAt j (pitch j o i) t →
    tickAt j (pitch j o i) t < edgeAge j.s l z + 3 →
    tapeAt (a:=a) j o i t k = board (a:=a) j o u v₀ l z i k

def PhaseGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ l, fine (a:=a) j o u v₀ l →
    (Ballot.plan j.s l).Phase (Ballot.dst l)
      (fun z => Ballot.focus (board (a:=a) j o u v₀ l z)) 0

def RailGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ l, fine (a:=a) j o u v₀ l →
    ∀ (g' : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
    board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration (Scalar.index j.s g'.val k.val)
      (Slot.box (Slot.vote l.val) (Scalar.rail j.s g')) = Ribbon.symbols j.s a.scale (asleep j.s (inkAt j o v₀)) g' k

end
end Gacs.Paper.Frontier.Cradle.Glass

