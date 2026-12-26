module

public import Gacs.Paper.S17.Relight.GuardAge
public import Gacs.Paper.S17.ScarSides
public import Gacs.Paper.S11.Charged

/-! §17.2. A clock cannot both wrap and thaw during the short clearing interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- During at most 129 upper periods the death counter
loses at most 131 units, including a partial first call. -/
theorem two_reserves (run : MemberRun j.A x a b) (short : b ≤ a+129*j.s.high) :
    j.dieLeft x a ≤ j.dieLeft x b + 131 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap : g.n ≤ 131 := by
    by_contra! long
    have k : 130+1 < g.n := long
    have spend := interior_toll g run 130 k
    have d := le_of_add_le_add_left (spend.trans ((g.point k.le).2.1.trans short))
    have ratio : 402*j.s.high ≤ 403*j.s.low := by
      unfold Level.high Level.low
      exact_mod_cast j.s.plan.lock_cost j.s.n
    have pos : 0 < j.s.low := j.M.P.pos
    change (↑(130:ℕ):Time)*j.s.low ≤ _ at d
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_natCast,NNReal.coe_zero] at d ratio pos
    norm_num at d
    linarith
  exact (j.spent_run run g (fun y => Fourteen.left y.death) spend_death).trans
    (Nat.add_le_add_left cap _)
end Stage

end
end Gacs.Paper.Frontier
