module

public import Gacs.Paper.Frontier.DuetConeSide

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
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

/-- Follow only genuine members sharing this raw origin. This statement
allows an arbitrary number of losses and regrants anywhere in the cone,
including at the inspected site. -/
structure Watch (j : Stage a.design δ) (o : ℤ) (i : ℕ) (w h : Time) : Prop where
  floor : 2*j.s.high ≤ w
  soon : h < w+(j.s.compute:Time)*j.s.low
  clear : ∀ k < j.s.Q, ∀ t, w < t → arrives j.s i k t h → viewed j.A (pitch j o k) t
  seed : ∀ k < j.s.Q, (j.data (pitch j o k) w).kind.live ∧
    (j.data (pitch j o k) w).kind ≠ .member

def Meter (j : Stage a.design δ) (o : ℤ) (k : ℕ) (w t : Time) :=
  belonging j.A o (pitch j o k) t →
    w + (posAge j (pitch j o k) t:Time)*j.s.low ≤ t

def RegrantGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {w h : Time} {i : ℕ},
    Watch (a:=a) j o i w h → ∀ k < j.s.Q, ∀ t, w ≤ t → arrives j.s i k t h →
      Meter (a:=a) j o k w t
end
end Gacs.Paper.Frontier.Cradle.Glass

