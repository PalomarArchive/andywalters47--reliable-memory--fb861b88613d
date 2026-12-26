module

public import Gacs.Paper.S17.FullSupport

/-! 16.4 → removal of old pulses. Work directly on the coupled projection of every actual level, with the real inter-switch bound. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

/-- A visible bond at the actual spacing permits a stale pin to be
renewed only by an eligible pin read on the same side. -/
theorem extinguish (life : MemberRun j.A x a b) (age : a+tau (coolTime+1) j.M.P.upper ≤ b)
    (faces : ∀ u ∈ Set.Icc a b, Gap15.neighborsAt j.A x r u)
    (remote : ∀ u ∈ Set.Icc a b,
      ¬shortPin r n (j.A.F (j.h (Gap15.near j.A x r) u)).frozen)
    (cap : n+1 < Twelve.reach) :
    ¬shortPin r (n+1) (j.A.F (j.h x b)).frozen := by
  let debt (v : j.L.S) := pinDebt r (n+1) (stored (j.cell v).2)
  apply (pin_bounds r (n+1) (stored (j.cell (j.h x b)).2)).1.mp
  refine Fourteen.ready life.run (work := debt)
    (fun _ => (pin_bounds _ _ _).2) ?_ age
  intro u z au ub step
  have follow := j.physical (atTime j.h u) x _ step
  obtain ⟨edge,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl)
    j.ground (life.tests u ⟨au,ub⟩) (faces u ⟨au,ub⟩)
  have law := full_pulse follow (life.live u ⟨au,ub⟩)
  unfold debt
  rw [law,propped_debt (.inl cap)]
  apply pin_decreases (j:=r)
  · exact edge
  change ¬shortPin r n ((localView j.portal j.A.h x u).side r).frozen
  have eq := congrArg (fun z => ¬ shortPin r n z.frozen) read
  exact eq.mpr (remote u ⟨au,ub⟩)

/-- The time for one more level: a full timer up to `delta`, one call past it. -/
def pinStep (n : ℕ) : Time := if n < delta then tau (coolTime+1) j.M.P.upper else tau 1 j.M.P.upper

/-- One level of the ladder at any height. Past `delta` the cell itself must also be clear a level lower. -/
theorem fade (life : MemberRun j.A x a b) (age : a+j.pinStep n ≤ b)
    (faces : ∀ u ∈ Set.Icc a b, Gap15.neighborsAt j.A x r u)
    (remote : ∀ u ∈ Set.Icc a b,
      ¬shortPin r n (j.A.F (j.h (Gap15.near j.A x r) u)).frozen)
    (self : ∀ u ∈ Set.Icc a b, ¬shortPin r n (j.A.F (j.h x u)).frozen)
    (firm : n+1 < Twelve.reach ∨ ∀ u ∈ Set.Icc a b, Control.lackSide (j.takenAt x u) ≠ some r) :
    ¬shortPin r (n+1) (j.A.F (j.h x b)).frozen := by
  by_cases low : n < delta
  · rw [pinStep,ite_eq_left low] at age
    exact j.extinguish life age faces remote (by change n < 21 at low; change n+1 < 63; omega)
  rw [pinStep,ite_eq_right low] at age
  let left (v : j.L.S) : ℕ := if shortPin r (n+1) (stored (j.cell v).2).pin then 1 else 0
  have done : left (j.h x b) = 0 := by
    refine Fourteen.ready life.run (work := left) (N:=1)
      (fun _ => by unfold left; split <;> omega) ?_ age
    intro u z au ub step
    have follow := j.physical (atTime j.h u) x _ step
    obtain ⟨edge,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl)
      j.ground (life.tests u ⟨au,ub⟩) (faces u ⟨au,ub⟩)
    have law := full_pulse follow (life.live u ⟨au,ub⟩)
    left
    unfold left
    rw [law]
    apply ite_eq_right
    refine mt (propped_short (firm.imp_right fun g => g u ⟨au,ub⟩)).mp ?_
    apply far_call _ _ (not_lt.mp low)
    · exact fun e => e.2.1 edge
    · intro _
      have eq := congrArg (fun z => ¬ shortPin r n z.frozen) read
      exact eq.mpr (remote u ⟨au,ub⟩)
    exact self u ⟨au,ub⟩
  intro bad
  have one : left (j.h x b) = 1 := ite_eq_left bad
  omega

end Stage
end
end Gacs.Paper.Frontier
