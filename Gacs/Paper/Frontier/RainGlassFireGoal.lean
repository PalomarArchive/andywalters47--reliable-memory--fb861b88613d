module

public import Gacs.Paper.Frontier.RainGlassKeep
public import Gacs.Paper.Frontier.RainCall

/-! Physical issue. A switch in a print pass installs the actual paint instruction. A switch in the tally range installs the actual vote. -/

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

def FireGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ q t, u ≤ q → t ≤ v₀ →
    PhysicalRead j.A (pitch j o i) q t → ∀ (l : Fin 3) k, k < 512*j.s.Q →
    tickAt j (pitch j o i) q = Rain.turn j.s l + k →
    let x := eye a j o i q
    Ballot.slot j.s l i k x ∧ x.center.old.narrow = tapeAt (a:=a) j o i q ∧
      x.center.color = Stage.Launch.tone (atCell j.A ⟨pitch j o i,v₀⟩) ∧ tapeAt (a:=a) j o i t = Ballot.paint j.s l k x

def TallyGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ q t, u ≤ q → t ≤ v₀ →
    PhysicalRead j.A (pitch j o i) q t → 
    Rain.verdict j.s ≤ tickAt j (pitch j o i) q →
    tickAt j (pitch j o i) q < Rain.base j.s + 1600*j.s.Q →
    let x := eye a j o i q
    HomeBand.position j.s x.center.head.addr = i ∧
    x.center.old.narrow = tapeAt (a:=a) j o i q ∧ tapeAt (a:=a) j o i t = Rain.cast j.s x

end
end Gacs.Paper.Frontier.Cradle.Glass

