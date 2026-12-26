module

public import Gacs.Paper.Frontier.DuetPriorGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom

/-- A stopped retirement, viewed inside one undamaged cone. We need no
prediction about positions that will lose their guard near the end. -/
structure Tail (e : j.Task) (a c : Time) (i : ℕ) : Prop where
  bound : a ≤ c
  endAt : c ≤ e.u
  budget : byTime j.s a e.u (36*j.s.Q)
  bundle : ∀ k, Stage.around i 108 k →
    Seventeen.Locus.Column j.A (Nineteen.place j.s e.x k) a e.u
  row : members j.r j.h e.x a
  cold : coldRow j e.x a
  sealed : ∀ t ∈ Set.Icc a c, ∀ k, Stage.around i 108 k →
    belonging j.A e.x (Nineteen.place j.s e.x k) t →
    shut (stateRow j.r j.h e.x t k)
  inside : Stage.inside j.s i 108

def SealedCone : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    {a c : Time} {i n k : ℕ}, Tail e a c i → Stage.around i (108-n) k →
    n ≤ 108 → ∀ t ∈ Set.Icc a e.u, byTime j.s c t n →
    belonging j.A e.x (Nineteen.place j.s e.x k) t →
    shut (stateRow j.r j.h e.x t k)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

