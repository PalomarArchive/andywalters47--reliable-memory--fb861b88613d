module

public import Gacs.Paper.S17.FenceZone
public import Gacs.Paper.S17.RowJoin
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Supply the actual rival tests at all stages of a crossing using the same initial physical incident. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s} {u : Time}

/-- The ordinary target index belongs to the physical
opening, with no rounding convention on the exterior. -/
theorem in_opening (pos : r.L ≤ k) (last : k < r.R) :
    Seventeen.baseAt j.A e.y k ∈ e.opening r := by
  have h : (0:ℤ) < j.A.M.B := by exact_mod_cast j.A.M.width
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast pos) h.le) _,
    add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast last) h) _⟩

/-- The original Watch crossing premise used against a
nonmember at the wrong address. A held border replaces
this condition on the actual service prefix. -/
def cutInput (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) :=
  cleanCuts j.A (e.opening r) e.y (v+20*j.s.high) (v+60000000*j.s.high)

/-- Unresolved freshness of competing letters is required
only at an actual trial with a missing member. -/
def issuing (e : j.RecoveryWindow) (r : Rims j.s) (u : Time) :=
  let start := purged j.A u
  ∀ i, i < r.length → missingAt j.A e.y r start i →
    let x := r.point j.A e.y (i+1)
    ∀ y, y = x ∨ Seventeen.strip x j.M.B r.rightward y →
      ∀ t, preparedAt j.A start i ≤ t → t ≤ testedUntil j.A start i →
        awaiting j.portal (j.h y t) → validRival j.portal j.h y r.rightward t

/-- At such a trial no member beyond the target is leaving with a full run of marks. -/
def unbarred (e : j.RecoveryWindow) (r : Rims j.s) (u : Time) :=
  let start := purged j.A u
  ∀ i, i < r.length → missingAt j.A e.y r start i →
    let x := r.point j.A e.y (i+1)
    ∀ t, preparedAt j.A start i ≤ t → t ≤ testedUntil j.A start i →
      awaiting j.portal (j.h x t) → ¬barred (localView j.portal j.h x t) (!r.rightward)

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The two geometric trial guards follow without retaining
the original positions through the front. Only eligibility of
the actual competing announcements remains as a local input. -/
theorem front_rivals (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r)
    (border : Seventeen.Fence.border j.A (e.opening r) e.y 45 (v+22*j.s.high) (j.warmEnd u r))
    (later : v ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high) {tone : Bool}
    (rim : Seventeen.rimHue j.A (e.opening r) e.y tone (v+22*j.s.high) (j.warmEnd u r)) (bids : e.issuing r u) (free : e.unbarred r u)
    (k₀ : k < r.length) (hole : missingAt j.A e.y r (purged j.A u) k) :
    Rivals j.A j.portal (r.point j.A e.y (k+1)) r.rightward
      (preparedAt j.A (purged j.A u) k) (testedUntil j.A (purged j.A u) k) := by
  have F := q.fence f left right cover
  obtain ⟨lo,hi⟩ := service_time (u:=u) k₀
  have early : v+22*j.s.high+5632*j.A.M.P.upper ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have ok := r.motion k₀
  exact (F.through last).rivals (.inr border) (actualPurge j) (by decide) (in_opening ok.1 ok.2.1)
    (early.trans lo) hi j.fills.kind (bids k k₀ hole) (free k k₀ hole) (fun _ => rfl) j.fast_hue rim j.joins
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
