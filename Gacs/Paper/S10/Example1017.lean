module

public import Gacs.Paper.S10.Robust

/-! The corrected bottom of Example 10.17, p.106. The hypotheses
here are on the original time-marked transition and on a single
nearby table. No condition on the marked paths is assumed. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


open Seven (attempt covers region inside)
variable {Tr : MarkedRule q} {Q : Seven.Wide.Noise (q+1)} {ε : ℝ}
  (m : timeMark Tr) (p : 0 ≤ ε) (s : 4*ε ≤ 1/2)

def bottom : Rob (Base q) (Word q × Bool) where
  L := base q
  Tr := baseTr Tr
  B := 1
  width := by decide
  P := one
  ε := 4*ε
  ε' := ε
  noise := ⟨by positivity,by linarith⟩
  bias := ⟨p,by linarith⟩
  rules := base_rules Tr m

/-- All the restoration and computation events on the marked
history are measurable, including the actual random switches. -/
theorem base_observable : Observable (bottom m p s) (mark Tr) := by
  refine ⟨(base_view Tr).observations (base_positive Tr) _,?_⟩
  intro i x a
  change MeasurableSet {w | broken Tr w x a i}
  by_cases e : ∃ j, i = .rand j
  · obtain ⟨j,rfl⟩ := e
    have eq : {w | broken Tr w x a (.rand j)} =
        {w | clear (base q) 1 1 (mark Tr w) x a false} ∩
        {w | Rand (w (attempt a+1) x) = j} := Set.ext fun _ => coin_iff m j
    rw [eq]
    exact (clear_measurable (base q) (by decide : 0 < 1) (by norm_num : (0:Time) < 1)
      x a false (H := mark Tr) (base_view Tr)).inter
      (measurableSet_eq_fun ((measurable_of_finite Rand).comp (Strong.read_point _ _))
        measurable_const)
  · rw [Set.eq_empty_of_forall_notMem (s := {w | broken Tr w x a i})
      (fun _ => prohibited m (not_exists.mp e))]
    exact MeasurableSet.empty

def coinStrip (x : ℤ) (a : Time) : Seven.Rectangle :=
  ⟨x,x+1,a,a+2⟩

/-- The intended randomization takes place at a strictly
future date in the stated two-period range. -/
theorem coin_inside (x : ℤ) (a : Time) : inside (coinStrip x a) (attempt a) :=
  ⟨⟨le_rfl,lt_add_one _⟩,(first_range a).1.trans_lt (lt_add_one _),(attempt_range a).2.2⟩

/-- The strip used for the randomization budget fits inside
the direct protection rectangle. -/
theorem coin_subset (x : ℤ) (a : Time) : region (coinStrip x a) ⊆ region (W 1 1 x a false) := by
  rintro ⟨y,u⟩ ⟨⟨l,r⟩,g,z⟩
  change x ≤ y at l
  change y < x+1 at r
  change a < u at g
  change u ≤ a+2 at z
  rw [in_W,show y = x by omega]
  exact ⟨center_in (by decide) _ _,zero_le.trans_lt g,
    active_after g.le (z.trans (add_le_add_right (by norm_num) a))⟩

variable (h : Seven.Nearby Tr Q ε)
include h m

/-- Each computation test has the robust charge inside its
actual guard. A guarded coin costs at most one half plus ε,
with no factor for the alphabet size. -/
theorem base_computation (i : Computation) (x : ℤ) (a : Time) :
    covers Q (region (W 1 1 x a (wide i))) {w | broken Tr w x a i} (bound ε i) := by
  by_cases e : ∃ j, i = .rand j
  · obtain ⟨j,rfl⟩ := e
    exact Seven.monotone (Seven.wrongOr_paid h (coin_inside x a) j) (coin_subset x a)
      (fun w k => Or.inr ((coin_iff m j).mp k).2) le_rfl
  · have empty : {w | broken Tr w x a i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ => prohibited m (not_exists.mp e)
    rw [empty]
    exact Seven.impossible _ _ _

/-- Example 10.17 for the entrywise discrete application.
All the prescribed tests jointly have local certificates in
the same physical law, with ε₁ = 4ε and ε₁' = ε. -/
theorem example1017 : Seven.paid Q ((bottom m p s).tests (mark Tr) (base_observable m p s)) :=
  joint _ (base_restores h p) (base_computation m h)

end
end Gacs.Paper.Ten
