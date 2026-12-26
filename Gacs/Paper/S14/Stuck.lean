module

public import Gacs.Paper.S14.Still

/-! Inside the displayed region, the literal
13.3 and 14.17 rules produce the same age and
exact next profile. This witnesses a problem
with the reasoning for 15.14 at the rule level. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) (n : ℕ) (i : ℤ)

/-- An equal-age cell cannot advance by March
against a strictly nearer equal-age sibling. -/
theorem cannot_lead (u : Ten.Input (Cell s)) (j : Bool)
    (m : ahead (u.side j) u.center) (p : paired u j)
    (a : u.center.age = (u.side j).age) : ¬mayMarch u := by
  intro h
  have f := (h.2.2 j p.1 p.2).resolve_right fun allow => by
    have := allow.2.2.2.2
    rw [a] at this
    omega
  have t := (link_facts _ _ _ f).1
  have e := (plus_age h.2.1).1
  have y : centerDist (plus u.center) = centerDist u.center := rfl
  simp only [consistentTime,common,straddle,ahead,layer,cutPair,e,a,y] at t
  unfold ahead at m
  have sz := stages s
  omega

/-- With the center marked the entire displayed
region is immobile under March, regardless of timer
values. Noncentral cells cannot move past a nearer
sibling, and the center itself stays frozen. -/
theorem cold_march (w : Counter p₁) (h : -86 ≤ i ∧ i ≤ 86) :
    (march (ice s n i) w).1 = icy s n i := by
  by_cases m : i = 0
  · subst i
    apply Thirteen.stationary
    left
    change (ramp n 0).val ≠ 0
    rw [(ramp_origin _ 0).2]; decide
  obtain ⟨j,p⟩ := inward_near s n i h m
  have g := cannot_lead s _ _ p (ice_pair _ _ _ h j) rfl
  change (march (ice s n i) w).1 = (ice s n i).center
  simp [march,g]

/-- No cell in this region is exposed. Starting
from only one altered pointer and the stated initial
timer condition, the entire next Frozen field on
this region is the next ramp. -/
theorem cold_signal (w : Counter coolTime) (h : -86 ≤ i ∧ i ≤ 86)
    (l : n = 0 → i = 0 → w.val ≠ 1) :
    (∀ j, ¬exposed (ice s n i) j) ∧
    (freeze (ice s n i) w).1 = (icy s (n+1) i).frozen := by
  have t : ∀ j, ¬exposed (ice s n i) j := fun j k => k.2.1 (ice_pair s n i h j)
  refine ⟨t,?_⟩
  rw [freeze_propagates _ _ t]
  change (freezeRaw (ramp n (i + -1)) (ramp n i) (ramp n (i+1)) w).1 = ramp (n+1) i
  rw [← sub_eq_add_neg]
  exact ramp_step n i w l

/-- On the stationary profile there is a
nonzero central pointer despite no exposed edge
anywhere for 86 sites in either direction. The
three local conclusions hold for every phase of
both timers, for indefinitely many repeated reads. -/
theorem sustained (w : Counter p₁) (h : -86 ≤ i ∧ i ≤ 86) (v : Counter coolTime) :
    (icy s reach 0).frozen.val ≠ 0 ∧
    (∀ j, ¬exposed (ice s reach i) j) ∧
    (march (ice s reach i) w).1 = icy s reach i ∧
    (freeze (ice s reach i) v).1 = (icy s reach i).frozen := by
  obtain ⟨t,f⟩ := cold_signal s reach i v h (fun z => False.elim ((by decide : reach ≠ 0) z))
  refine ⟨?_,t,cold_march _ _ _ _ h,?_⟩
  · change (ramp reach 0).val ≠ 0
    rw [(ramp_origin _ 0).2]; decide
  · exact f.trans (ramp_holds _ (by omega) i)

end
end Gacs.Paper.Fourteen
