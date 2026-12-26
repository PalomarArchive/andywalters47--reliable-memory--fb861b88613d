module

public import Gacs.Paper.S17.RidgeCharge
public import Gacs.Paper.S17.Escrow

/-! §17.2. Recover the exact last protected part of a real terminal countdown. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- Two clipped endpoint dwells are the only loss relative to the
263 calls from a reset through the final armed state. -/
theorem full_bill (run : MemberRun j.A x a t)
    (fresh : 264 ≤ j.dieLeft x a) (last : j.dieLeft x t = 1) :
    a+261*j.s.low ≤ t := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have spend : j.dieLeft x a ≤ j.dieLeft x t+g.n :=
    j.spent_run run g (fun w => Fourteen.left w.death) spend_death
  have l : 261+1 < g.n := by omega
  change a+261*j.A.M.P.lower ≤ t
  simpa using (interior_toll g run 261 l).trans (g.point l.le).2.1

/-- Charging the actual dwell ratio leaves over 260 upper periods
between a settled mark and death. -/
theorem last_margin (run : MemberRun j.A x a t)
    (fresh : 264 ≤ j.dieLeft x a) (last : j.dieLeft x t = 1) :
    a+260*j.s.high < t := by
  refine lt_of_lt_of_le (add_lt_add_right ?_ a) (full_bill run fresh last)
  have paid : 402*j.s.high ≤ 403*j.s.low := by
    unfold Level.high Level.low
    exact_mod_cast j.s.plan.lock_cost j.s.n
  have lo : 0 < j.s.low := j.M.P.pos
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,
    NNReal.coe_zero] at paid lo ⊢
  linarith

/-- Every switch in the final 260 upper periods reads an exposed
port. A two-sided call would have reset both fast phases. -/
theorem last_exposed (run : MemberRun j.A x a t) (last : j.dieLeft x t = 1)
    (time : v ∈ Set.Icc a t) (date : t ≤ v+260*j.s.high)
    (old : a ≤ u) (step : PhysicalRead j.A x u v) :
    anyExposed (Control.read (j.readControl x u)) := by
  by_contra sheltered
  have init : j.dieLeft x v = 264 :=
    reset_paid (j.physical (atTime j.A.h u) x _ step.called)
      (run.live _ ⟨old,step.before.le.trans time.2⟩) (run.live _ time) sheltered
  exact date.not_gt (last_margin (run.during time.1 time.2 le_rfl) init.ge last)

/-- Actual armed fields give the last fast-call price. -/
theorem final_bill (hot : (j.readControl x u).center.2.death.dying = true)
    (delay : (j.readControl x u).center.2.death.wait.val = 1) :
    j.dieLeft x u = 1 := by
  change Fourteen.left (j.readControl x u).center.2.death = 1
  simp [Fourteen.left,hot,delay]

end Stage

end
end Gacs.Paper.Frontier
