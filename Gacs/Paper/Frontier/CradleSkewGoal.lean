module

public import Gacs.Paper.Frontier.CradleMeter

/-! §§13.3, 14.8 and 19.13. A real bound on clock skew from paid readings, not an age-lock assumption. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen

variable {p : Design} {δ : ℝ}

abbrev pitch (r : Stage p δ) (o : ℤ) (i : ℕ) := Nineteen.place r.s o i

abbrev posAge (r : Stage p δ) (x : ℤ) (v : Time) := (atCell r.A ⟨x,v⟩).age.val

/-- Evidence needed by the meter at a single writer. An adjacent
partner may be tracked with a different pre-interval. -/
structure Watched (r : Stage p δ) (x o : ℤ) (a u : Time) : Prop where
  run : Bank r.A x o a u
  col : Locus.Column r.A x a u
  reads : ∀ t ∈ Set.Icc a u, viewed r.A x t
  room : u ≤ a+reachSpan r.s

/-- At every time after a full Purge interval, consecutive writing
pitches are at most five ages apart. Their age clocks can be unequal. -/
def SkewGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {a t u : Time} {i : ℕ},
    funded r.s → i+1 < r.s.Q → Watched r (pitch r o i) o a u →
    Watched r (pitch r o (i+1)) o a u →
    a+267*r.s.high < t → t ≤ u →
    let x := posAge r (pitch r o i) t
    let y := posAge r (pitch r o (i+1)) t
    x ≤ y+5 ∧ y ≤ x+5

end
end Gacs.Paper.Frontier.Cradle.Splice

