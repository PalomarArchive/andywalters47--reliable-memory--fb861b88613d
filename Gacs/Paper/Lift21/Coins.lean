module

public import Gacs.Paper.Lift21.Stall
public import Gacs.Paper.Amplifier.Funding

/-! C ← 21.11. Instantiate the stopped-trial estimate with E’s actual §20.3 computations, never a new law at the simulated level. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Selector filtration Condition region)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ)

abbrev Request := Bool × ℤ × Time

def adverse (k : Condition Request) : Set (Sample b) :=
  {w | ∃ j x a, k = (.test (j,x,a),future b.plan n x a) ∧
    w ∈ compEvent u m n (.rand j) x a}

/-- The bias bound at every height gives a common cost for each
of the four possible adverse observations in 21.11. -/
theorem coin_price : price m n ≤ ticket := by
  apply ENNReal.ofReal_le_ofReal
  have h := (bias_tiny b.plan.large m.pos
    (((limit_bounds c b.plan).2.2.2 m.η m.small).1) n).2
  have r : (23:ℝ) ≤ b.plan.R := by exact_mod_cast b.plan.large
  have a : 1/(b.plan.R:ℝ)^2 ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

variable {J : Seven.Interval} {V : Seven.Region}
abbrev Pick (b : Bottom) (J : Seven.Interval) :=
  Selector (filtration (b.q+1)) J Request

def whereSpent (S : Pick b J) (w : Sample b) := region (S.choose w).2
def selected (S : Pick b J) : Set (Sample b) := {w | w ∈ adverse m u n (S.choose w)}

structure Draws (b : Bottom) (V : Seven.Region) (N : ℕ) where
  time : Fin N → Fin 4 → Seven.Interval
  pick : ∀ i j, Pick b (time i j)
  fits : ∀ i j w, whereSpent (pick i j) w ⊆ V
  apart : ∀ w i j k l, i ≠ k →
    Disjoint (whereSpent (pick i j) w) (whereSpent (pick k l) w)

variable {N : ℕ} (D : Draws b V N)

def faults (i : Fin N) (j : Fin 4) := selected m u n (D.pick i j)

end
end Gacs.Paper.Lift21
