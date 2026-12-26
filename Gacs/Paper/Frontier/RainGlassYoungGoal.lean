module

public import Gacs.Paper.Frontier.RainGlassIncoming
public import Gacs.Paper.S17.WholeCall

/-! §19.5. During a short uninterrupted live interval after a print, two actual matched parents prevent a first backward wrap. This suffices for all retention clocks. -/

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
structure Intact (j : Stage a.design δ) (o : ℤ) (w h : Time) : Prop where
  range : w ≤ h
  soon : h < w+(j.s.compute:Time)*j.s.low
  held : ∀ i < j.s.Q, ∀ t ∈ Set.Icc w h, (j.data (pitch j o i) t).kind.live
  seen : ∀ i < j.s.Q, ∀ t ∈ Set.Ioc w h, viewed j.A (pitch j o i) t

def YoungRailGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {d : Bool} {u w h : Time},
    Studio j o u w d → Intact (a:=a) j o w h → Road (a:=a) j o w h
end
end Gacs.Paper.Frontier.Cradle.Glass

