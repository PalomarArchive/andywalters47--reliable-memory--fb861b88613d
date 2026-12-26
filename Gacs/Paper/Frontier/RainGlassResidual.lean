module

public import Gacs.Paper.Frontier.RainGlassResidualGoal

/-! Initial activation and all later creation obligations are now confined to the complement of the fresh uninterrupted conversions proved in converted. -/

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
theorem residual : ResidualGoal := by
  constructor
  · intro rest g j init seen run x t hit cap
    by_cases ordinary : Ordinary g j x t
    · obtain ⟨d,code,_⟩ := converted g j init x t cap.1.1.2.2 ordinary.1 ordinary.2
      exact ⟨_,congrArg (fun y : j.U.S => y.2.1) (foundWord g j x t d code)⟩
    exact rest g j init seen run x t hit cap ordinary
  intro rest g j init seen e
  by_cases ordinary : Ordinary g j e.x e.v
  · obtain ⟨d,code,_⟩ :=
      converted g j init e.x e.v e.hit.1.1.2.2 ordinary.1 ordinary.2
    have eq := e.hit.2.2.2.trans (foundWord g j e.x e.v d code)
    unfold Newborn.Impression
    rw [eq]
    rfl
  exact rest g j init seen e ordinary
end
end Gacs.Paper.Frontier.Cradle.Glass

