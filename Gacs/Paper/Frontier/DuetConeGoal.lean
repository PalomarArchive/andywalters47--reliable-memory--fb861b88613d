module

public import Gacs.Paper.Frontier.DuetEarlyPrint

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

/-- A dependency at pitch k can reach i only after paying at least
one quarter-dwell per spatial hop. -/
def arrives (s : Level) (i k : ℕ) (t h : Time) :=
  t+((i-k+(k-i):ℕ):Time)*(s.low/4) ≤ h

structure Cone (j : Stage a.design δ) (o : ℤ) (i : ℕ) (w h : Time) : Prop where
  soon : h < w+(j.s.compute:Time)*j.s.low
  held : ∀ k < j.s.Q, ∀ t, w ≤ t → arrives j.s i k t h →
    (j.data (pitch j o k) t).kind.live
  seen : ∀ k < j.s.Q, ∀ t, w < t → arrives j.s i k t h →
    viewed j.A (pitch j o k) t

def ConeGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {d : Bool} {u w h : Time} {i : ℕ},
    Studio j o u w d → w ≤ h → i < j.s.Q → Cone (a:=a) j o i w h →
    Span (a:=a) j (pitch j o i) w h
end
end Gacs.Paper.Frontier.Cradle.Glass

