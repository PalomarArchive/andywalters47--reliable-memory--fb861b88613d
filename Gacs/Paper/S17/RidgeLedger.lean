module

public import Gacs.Paper.S17.RidgePace

/-! Real time implied by a metered old-column transition under the charged rate. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- A deep service with genuine initial resets supplies more
than 2827 upper periods at the actual scale ratio. -/
theorem slow_margin (run : MemberRun j.A x a b)
    (fresh : j.dieLeft x a = 264) (start : j.slowLeft x a = 2838)
    (due : j.dieLeft x b = 1) (meter : j.metered x a b) :
    a+2827*j.s.high < b := by
  have bound : a+44*j.s.high+2*j.s.high ≤ b := by
    rw [add_assoc,←add_mul]
    exact le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) (last_margin run fresh.ge due).le
  have ready : a+44*j.s.high ≤ b := le_self_add.trans bound
  obtain ⟨u,far,last,_,read⟩ := (run.during le_self_add ready le_rfl).latest bound
  have end' := (meter u b far last.le le_rfl read (by omega)).2
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have spend := meter_run run g start meter
  change (if 264 < j.slowLeft x a then j.slowLeft x a else j.dieLeft x a) ≤
    (if 264 < j.slowLeft x b then j.slowLeft x b else j.dieLeft x b) + g.n at spend
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at spend
  have l : 2835+1 < g.n := by omega
  have paid : 402*j.s.high ≤ 403*j.s.low := by
    unfold Level.high Level.low
    exact_mod_cast j.s.plan.lock_cost j.s.n
  have lo : 0 < j.s.low := j.M.P.pos
  have price : 2827*j.s.high < 2835*j.s.low := by
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_zero] at paid lo ⊢
    linarith
  have enough : a+2835*j.s.low ≤ b := by
    change a+2835*j.A.M.P.lower ≤ b
    simpa using (interior_toll g run 2835 l).trans (g.point l.le).2.1
  exact (add_lt_add_right price _).trans_le enough

/-- The same deep-call tests suffice when starting again at an
intermediate restored service. -/
theorem metered.later (g : j.metered x a t) (atOrAfter : a ≤ b) :
    j.metered x b t := by
  intro u y h
  exact g u y ((add_le_add_left atOrAfter _).trans h)
end Stage

end
end Gacs.Paper.Frontier
