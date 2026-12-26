module

public import Gacs.Paper.Lift21.Weights

/-! D → Pursuit.forward via 21.11. Relate actual stage ages to the growth, fit and contest dates. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen

variable {s : Level} {L : ℕ} {a b t : Time}

/-- A report during one stage. The two delay bounds measure
physical time from the start anchor and to the next anchor. -/
structure PhaseAt (L : ℕ) (a b t : Time) (x : Sprout s) : Prop where
  span : 4*x.size.val ≤ 5*L
  reach : centerDist x.toCell ≤ x.size.val
  entered : x.stageStart.val ≤ x.age.val
  remains : x.age.val ≤ x.stageEnd.val
  elapsed : t ≤ a + ageTime s (x.age.val-x.stageStart.val) + clockMass s L/1000
  pending : b ≤ t + ageTime s (x.stageEnd.val-x.age.val) + clockMass s L/1000

/-- Multiplying two age counts by the maximum dwell and p₁
preserves their order. This direction needs only nonnegativity. -/
theorem age_bound {n k : ℕ} (s : Level) (h : 10*n ≤ k) :
    ageTime s n ≤ ageTime s k / 10 := by
  apply (le_div_iff₀ (by norm_num : (0:Time) < 10)).mpr
  have z : (10:Time)*n ≤ k := by exact_mod_cast h
  unfold ageTime
  convert mul_le_mul_of_nonneg_left z (zero_le : 0 ≤ s.high*(p₁:Time)) using 1
  ring

/-- Inside the common physical time interval, both the offering
and accepting tests of 14.15–16 pass at that letter. -/
theorem PhaseAt.windows {x : Sprout s} (p : PhaseAt L a b t x)
    (l : 0 < L) (h : interiorDate (stride s L) a b t)
    (room : 75*(p₂+1) ≤ s.plan.R) (r : Time) (ratio : r ≤ 3/2) :
    pushWindow x r ∧ yieldWindow x r := by
  have z := trim_pay s L l p.span
  have d : s.plan.R*x.size.val < 10*(x.age.val-x.stageStart.val) := by
    by_contra! e
    have v := p.elapsed
    have w := age_bound s e
    have k := h.1
    rify at v w k z
    linarith
  have q : s.plan.R*x.size.val < 10*(x.stageEnd.val-x.age.val) := by
    by_contra! e
    have v := p.pending
    have w := age_bound s e
    have k := h.2
    rify at v w k z
    linarith
  have i := p.entered
  have j := p.remains
  apply common_window x r ratio room p.reach
  · change x.stageStart.val+s.plan.R*x.size.val/10 ≤ x.age.val ∧
      x.age.val < x.stageEnd.val
    omega
  · omega

/-- A completed start-to-start stage of declared initial size n.
The discrepancy is measured relative to the nominal duration. -/
def cadence (s : Level) (L : ℕ) (a b : Time) :=
  ∃ n : GSize s, 4*L ≤ 5*n.val ∧ 4*n.val ≤ 5*L ∧
    a + clockMass s n.val ≤ b + clockMass s L/1000 ∧
    b ≤ a + ageTime s (s.plan.R*n.val) + clockMass s L/1000

/-- Any comparable stage with the stated dwell bounds has the
spacing and first-choice lag needed by the four observations. -/
theorem cadence.times (h : cadence s L a b) :
    a+stride s L ≤ b ∧ 5*b ≤ 5*a+12*stride s L := by
  obtain ⟨n,l,u,d,e⟩ := h
  have v := early_pay s L l
  have r := late_pay s L u
  rify at d e v r ⊢
  constructor <;> linarith

/-- Select the earlier three opportunities and the first later
one. Only their physical dates and the per-stage estimates enter. -/
def contest (v : 0 < L) (d : ℕ → Time) (q : d 0 ≤ a)
    (z : ∀ i < 3, cadence s L (d i) (d (i+1)))
    (m : cadence s L a b) (k : ∃ c ≤ d 0, cadence s L c a) :
    ContestClock (stride s L) where
  early := d
  late := a
  last := b
  pos := by have := mass_pos s L v; unfold stride; positivity
  first := q
  lag := by
    obtain ⟨c,g,w⟩ := k
    exact w.times.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left g zero_le) _)
  spacing i h := (z i h).times.1
  other := m.times.1

end
end Gacs.Paper.Lift21
