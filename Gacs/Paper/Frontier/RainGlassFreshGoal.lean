module

public import Gacs.Paper.Frontier.RainGlassYoung

/-! Physical case common to early and ordinary captures. Infer all print and age facts from one earlier nonmember, continuous occupation, and damage clearance. -/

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
open FirstHue
/-- The surveyed startup interval. Only the first 1200 QH use the
backward germ cone. Late inspections are charged to deepPast. -/
structure ClearHistory {P : Design} (j : Stage P δ) (o : ℤ) (h : Time) : Prop where
  beginAt : ∀ t ≤ h, t ≤ 1200*(j.s.Q:Time)*j.s.high →
    FirstHue.cone j o (1800*j.s.Q) t
  strip : ∀ {v t : Time}, t ≤ h → 2*j.s.high ≤ v → t ≤ v+reachSpan j.s → Survey j o v t

/-- A single nonmember this far back certifies a fresh conversion.
This makes no assumptions on its colour, age, tape or neighbourhood. -/
structure FreshBody {P : Design} (j : Stage P δ) (o : ℤ) (h : Time) : Prop where
  active : ∀ i < j.s.Q, ∀ t ≤ h, h ≤ t+1033*(j.s.Q:Time)*j.s.high →
    (j.data (pitch j o i) t).kind.live
  newAt : ∃ k < j.s.Q, (j.data (pitch j o k) (h-500*(j.s.Q:Time)*j.s.high)).kind ≠ .member

def ConvertedGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth →
    ∀ o h, cohort j.r j.h o h → ClearHistory j o h → FreshBody j o h →
    ∃ d, signedAt g j o h d ∧
      ∃ c, ∀ i < j.s.Q, (atCell j.A ⟨pitch j o i,h⟩).color = c

def StartClearGoal : Prop :=
  ∀ g (R : Rise (Assembly.receiver.design g) g.val) {o : ℤ} {v : Time},
    let j := lower R
    FirstHue.inner R o → byStart R v → ClearHistory j o v
end
end Gacs.Paper.Frontier.Cradle.Glass

