module

public import Gacs.Paper.Frontier.RainGlassConverted

/-! Narrow both actual birth obligations exactly where a fresh conversion is already proved. Preserve the original conclusion on all other inputs. -/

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
open WorkBand.Cycle
def Ordinary (g : Goal) (j : MachineStage g) (x : ℤ) (t : Time) :=
  ClearHistory j x t ∧ FreshBody j x t

abbrev EarlyRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    Stage.evaluated Assembly.receiver g j →
    ∀ x t, j.startCapture x t → Entry j x t → ¬ Ordinary g j x t →
      ∃ b : Bool, ((Assembly.receiver.design g).cell (j.n+1)
        (content j.r.tracks (block j.s j.L j.h x t))).2 = Control.Natal.print j.s.next b

abbrev LateRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.Born, ¬ Ordinary g j e.x e.v → Newborn.Impression j e

def ResidualGoal : Prop :=
  (EarlyRest → Ignition.Printed) ∧
  (LateRest → ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.Born, Newborn.Impression j e)
end
end Gacs.Paper.Frontier.Cradle.Glass

