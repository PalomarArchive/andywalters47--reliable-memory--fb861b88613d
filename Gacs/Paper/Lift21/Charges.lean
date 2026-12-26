module

public import Gacs.Paper.Lift21.FundGroup

/-! D → C. Charge simultaneous competing centers without multiplying overlapping correction windows. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ)
    {V : Seven.Region} {N : ℕ} (D : Draws b V N)

/-- Adjacent simultaneous centers can have overlapping correction
windows. Require disjointness only for their primary observations. -/
def Apart := ∀ w i j l, j ≠ l →
  Disjoint (primary n (D.pick i j) w) (primary n (D.pick i l) w)

/-- The four charges sharing an attempt use the primary product
and the correction sum. Full windows are separated across attempts. -/
theorem coins (h : Ready b.plan) (p : Funded u m) (d : Sources u m) (ap : Apart n D)
    (g : ℕ) :
    Seven.covers m.matrix V (stalled (faults m u n D) g)
      (ENNReal.ofReal (2^g * (63/64)^N)) :=
  stall_cost (U := fun i j => whereSpent (D.pick i j)) group_price
    (fun i => attempt_cost m u n (J := D.time i) (D.pick i) h p d (D.fits i)
      (fun w => ap w i)) D.apart g

end
end Gacs.Paper.Lift21
