module

public import Gacs.Paper.Amplifier.Refill

/-! Consumer E, the control part of 21.4.
Use 21.3 independently of color. The only
remaining local actions are those of an
attacker after loss of the last contact. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (u : Image b) (w : Sample b) (n : ℕ)

def safe (x : ℤ) (a t : Time) (R : ℤ) :=
  ∀ y, |y-x| ≤ R → ∀ r, r ≤ t+3*upper b.plan.R n → a < r+look b.plan n+6*upper b.plan.R n →
    Ten.point y r ∉ scars b n w

def replenish := ∀ x a t d, a ≤ t → a < d+look b.plan n → 0 < d →
  safe w n x a t (9*B b.plan.R n) →
  trailing u w n x d t → refills u w n x d t

/-- On each tile losing contact the
attacker's creation races suffice to keep
control throughout the specified interval,
without a uniform lower dwell bound. -/
theorem persistent (o : Orbit b) (h : markedHistory o n w)
    (p : replenish (shown o) w n) {x : ℤ} {a t : Time}
    (l : a ≤ t) (k : safe w n x a t (9*B b.plan.R n)) (g : control (shown o) w n x a) :
    control (shown o) w n x t := by
  by_cases c : touches (shown o) w n x t
  · exact occupied_controls _ _ _ _ c
  obtain ⟨r,⟨r₀,r₁⟩,r₂⟩ := g.2
  obtain ⟨d,e,s⟩ := last_gap w n x o h (r₀.trans l) r₂ c
  have m : 0 < d := zero_le.trans_lt e
  have z : a < d + look b.plan n :=
    (show a < r+look b.plan n from r₁).trans (add_lt_add_left e _)
  exact refill_control _ _ _ _ s m (p x a t d l z m k s)

/-- The exact funded terminal window
contains the whole cone and all preceding
contact tests for the shorter duration. -/
theorem safe_of_quiet {x : ℤ} {a t h : ℕ}
    (k : t ≤ a+h*upper b.plan.R n)
    (g : quiet w n x (t+3*upper b.plan.R n) (2*reach b.plan n h)
      ((h+Twelve.span₀+11)*upper b.plan.R n)) :
    safe w n x a t (reach b.plan n h) := by
  intro y d r j e
  refine g y (by omega) r (by simpa using j) ?_
  have m : (t:Time) ≤ a+(h:Time)*upper b.plan.R n := by exact_mod_cast k
  unfold look at e
  push_cast
  have m' := NNReal.coe_le_coe.mpr m
  have e' := NNReal.coe_lt_coe.mpr e
  rw [← NNReal.coe_lt_coe]
  push_cast at *
  linarith

/-- Each local seven-body tube inside
the wider cone inherits all its tests,
at every earlier endpoint. -/
theorem local_safe {x y : ℤ} {a t v : Time} {R : ℤ}
    (g : safe w n x a t R)
    (d : |y-x|+9*(B b.plan.R n:ℤ) ≤ R) (k : v ≤ t) :
    safe w n y a v (9*B b.plan.R n) := by
  intro z p r e
  refine g z ?_ r (e.trans (add_le_add_left k _))
  have := abs_sub_le z y x
  omega

end
end Gacs.Paper.SelfOrg
