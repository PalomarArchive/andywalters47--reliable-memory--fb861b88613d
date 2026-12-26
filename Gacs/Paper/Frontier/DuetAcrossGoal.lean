module

public import Gacs.Paper.Frontier.DuetStays

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b c t v u : Time}

/-- The control strip during a Finish crossing. The ages of
adjacent siblings may still belong to different periods. -/
structure Across (j : Stage p d) (x : ℤ) (i m : ℕ) (t : Time) : Prop where
  life : ∀ k, around i m k → member j.A (Nineteen.place j.s x k) t
  edge : ∀ k, around i m k → around i m (k+1) →
    siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) true

structure Carriage (j : Stage p d) (x : ℤ) (a b : Time) (i m : ℕ) (t : Time) : Prop where
  line : ∀ w ∈ Set.Icc a t, j.Across x i m w
  hold : ∀ w ∈ Set.Icc b t, ∀ k, around i m k →
    (stateRow j.r j.h x w k).doomed = false

def CrossGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i l : ℕ} {a b c t : Time},
    Caller.Clip j x a b c l → c ≤ splitEnd j.s b → c ≤ t → byTime j.s c t 108 →
    inside j.s i (Twelve.reach+108) → j.cleanStrip x i (Twelve.reach+108) a t →
    j.Carriage x a b i Twelve.reach t

end
end Gacs.Paper.Frontier.Stage

