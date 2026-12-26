module

public import Gacs.Paper.Amplifier.Meeting

/-! Consumer E, Lemma 21.8 for variant
1. Use one centered upper controller to
produce a crossing and require the actual
color traces out of the represented
colonies. The two jobs are separate. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (o : Orbit b) (w : Sample b) (n : ℕ) (x : ℤ) (a : ℕ)

def centered (f : Layout) (n : ℕ) (x : ℤ) := x-(B f.R (n+1):ℤ)/2

def controlledUp :=
  ∀ y, downArea b.plan n x y → control (shown o) w (n+1) y a

def upperHit (z : ℤ) (r : Time) (v : Paint) :=
  across b.plan (n+1) (centered b.plan n x) z ∧
    recent b.plan (n+1) a r ∧ see (shown o) (n+1) w z r = some v

inductive Lineage : ℤ → Time → Paint → Prop
  | represented {y t d} (seen : see (shown o) n w y t = some d)
      {k z r v} (inside : downArea b.plan n x k) (over : across b.plan (n+1) k z)
      (date : recent b.plan (n+1) a r) (live : see (shown o) (n+1) w z r = some v)
      (distance : |y-z| < 2*(B b.plan.R (n+1):ℤ)) (link : d.color = v.color) :
      Lineage y t d
  | inherit {y t d z r v} (prev : Lineage z r v)
      (step : r < t) (dist : |y-z| ≤ (B b.plan.R n:ℤ))
      (seen : see (shown o) n w y t = some d) (link : d.color = v.color) :
      Lineage y t d

def arms := ∀ y a', downward w n y a' → controlledUp o w n y a' →
  ∀ z r v, upperHit o w n y a' z r v →
    crossed o w n y a' ∧
    ∀ p t d, across b.plan n y p → recent b.plan n (due b.plan n a') t →
      see (shown o) n w p t = some d → Lineage o w n y a' p t d

/-- Every recorded copy on a trace back
to an upper colony preserves the common
initial color of the upper strip. -/
theorem trace_color {s : Strong.Word 1} {y : ℤ} {v : Time} {d : Paint}
    (k : ∀ z, downArea b.plan n x z → blue (shown o) w s (n+1) a z)
    (p : Lineage o w n x a y v d) : d.color = s := by
  induction p with
  | represented _ i f r g _ e => exact e.trans ((k _ i).2.2 _ _ _ f r g)
  | inherit _ _ _ _ e ih => exact e.trans ih

end
end Gacs.Paper.SelfOrg
