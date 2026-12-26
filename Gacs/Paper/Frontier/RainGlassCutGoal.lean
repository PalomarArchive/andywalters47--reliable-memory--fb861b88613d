module

public import Gacs.Paper.Frontier.RainGlassFire

/-! The input to each encoding pass at its first physical encoding call. Neighbor alignment is explicit. -/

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

def face (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (i k : ℕ) : Time :=
  if h : ∃ t, Enter (a:=a) j o u v₀ i k t then h.choose else u

def fine (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (l : Fin 3) : Prop :=
  ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀, ∀ k < 512*j.s.Q,
  tickAt j (pitch j o i) t = Rain.turn j.s l + k →
  ∀ d : Bool, let h := if d then i+1 else i-1
  (d = false → 0 < i) → h < j.s.Q →
  Rain.turn j.s l+k ≤ tickAt j (pitch j o h) t+1 ∧
    tickAt j (pitch j o h) t ≤ Rain.turn j.s l+k+1

abbrev bankTime (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (l : Fin 3) (i z : ℕ) :=
  face (a:=a) j o u v₀ i (Rain.turn j.s l + (2*j.s.Q + 3*z))

def board (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (l : Fin 3) (z : ℕ) : Plane :=
  fun i => tapeAt (a:=a) j o i (bankTime (a:=a) j o u v₀ l i z)

def CutGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ k, Rain.base j.s < k →
    k ≤ Rain.base j.s + 1600*j.s.Q →
    let t := face (a:=a) j o u v₀ i k
    Enter (a:=a) j o u v₀ i k t ∧
      ∃ q, u < q ∧ PhysicalRead j.A (pitch j o i) q t ∧
        tickAt j (pitch j o i) q + 1 = k

def CarryGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ l : Fin 3, fine (a:=a) j o u v₀ l →
    ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀,
    Rain.turn j.s l + 2*i < tickAt j (pitch j o i) t →
    tickAt j (pitch j o i) t ≤ Rain.turn j.s l + 2*j.s.Q →
    tapeAt (a:=a) j o i t Systematic.relay = inkAt j o v₀ ∧
      tapeAt (a:=a) j o i t Header.prepared = Start.LiftDigits.bit j.s.next i (inkAt j o v₀)

def PlacedGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ l : Fin 3, fine (a:=a) j o u v₀ l →
    ∀ {r : ℕ}, Scale j.s.plan r →
    laidOut j.s (asleep j.s (inkAt j o v₀)) (fun z => Ballot.focus (board (a:=a) j o u v₀ l z)) 0

end
end Gacs.Paper.Frontier.Cradle.Glass

