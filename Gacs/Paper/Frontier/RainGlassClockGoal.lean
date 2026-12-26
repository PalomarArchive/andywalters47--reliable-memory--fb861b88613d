module

public import Gacs.Paper.Frontier.RainGlassHeader

/-! §§14.8, 19.13. The cuts are physical times at individual pitches. Neither a common clock nor a unique update at a given age is assumed. -/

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

def Enter (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (i k : ℕ) (t : Time) : Prop :=
  u < t ∧ t ≤ v₀ ∧ tickAt j (pitch j o i) t = k ∧
    ∀ q ∈ Set.Ico u t, tickAt j (pitch j o i) q < k

def EnterGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ k, Rain.base j.s < k →
    k ≤ Rain.base j.s + 1600*j.s.Q →
    ∃ t, Enter (a:=a) j o u v₀ i k t

def OrderGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ q t, u ≤ q → q ≤ t → t ≤ v₀ →
    tickAt j (pitch j o i) q ≤ tickAt j (pitch j o i) t

/-- To preserve a tape assertion while an age interval runs, only
the physical writes matter. All ignored calls and dwell times vanish. -/
def PreserveGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ q t, u ≤ q → q ≤ t → t ≤ v₀ →
    Rain.base j.s ≤ tickAt j (pitch j o i) q →
    ∀ P : Thread → Prop, P (tapeAt (a:=a) j o i q) →
    (∀ v w, u ≤ v → q < w → w ≤ t → PhysicalRead j.A (pitch j o i) v w →
      P (tapeAt (a:=a) j o i v) → P (tapeAt (a:=a) j o i w)) →
    P (tapeAt (a:=a) j o i t)

end
end Gacs.Paper.Frontier.Cradle.Glass

