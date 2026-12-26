module

public import Gacs.Paper.Frontier.DuetTwoCuts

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

open WorkBand.Cycle.Shelter.Duet
namespace Wing

/-- A slice ending as soon as a single pass has run. Neither of its
other two passes need have an undamaged interval on this side of the hit. -/
structure Band {p : Design} (j : Stage p δ) (o : ℤ) (u v₀ : Time) (b : Bool) (l : Fin 3) : Prop where
  inside : u < v₀
  floor : 2*j.s.high ≤ u
  live : ∀ t ∈ Set.Icc u v₀, Mark j o t b (lossJ j.s)
  clear : ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀, viewed j.A (pitch j o i) t
  low : ∀ i < j.s.Q, posAge j (pitch j o i) u < launch j.s l
  high : ∀ i < j.s.Q, commit j.s l ≤ posAge j (pitch j o i) v₀

/-- Only after the first Q relay calls do we use neighbouring program clocks. -/
def Sync (j : Stage a.design δ) (o : ℤ) (u v₀ : Time) (l : Fin 3) : Prop :=
  ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀, ∀ k, j.s.Q ≤ k → k < 347*j.s.Q →
  tickAt j (pitch j o i) t = Rain.turn j.s l + k →
  ∀ d : Bool, let h := if d then i+1 else i-1
  (d = false → 0 < i) → h < j.s.Q →
  Rain.turn j.s l+k ≤ tickAt j (pitch j o h) t+1 ∧
    tickAt j (pitch j o h) t ≤ Rain.turn j.s l+k+1

/-- Executing just the unaffected part of §19.13 writes this pass's digit. -/
def HalfRailGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ l, Band j o u v₀ b l → Sync (a:=a) j o u v₀ l →
    ∀ (g' : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
    board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration (Scalar.index j.s g'.val k.val)
      (Slot.box (Slot.vote l.val) (Scalar.rail j.s g')) = Ribbon.symbols j.s a.scale (asleep j.s (inkAt j o v₀)) g' k

end Wing
end
end Gacs.Paper.Frontier.Cradle.Glass

