module

public import Gacs.Paper.Gap15.ClockPriorRun
public import Gacs.Paper.S17.WholePin

/-! G · §16.4 → §20.2. Count all actual calls on one body column, charging both partial endpoints. With no reverse crossing into the last age, the number of lower dwells controls the upper drift of the age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

theorem grid_span (r : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    (length : b ≤ a+(n:Time)*j.s.high) : g.n ≤ 2*n+2 := by
  by_contra! fail
  have k : 2*n+1+1 < g.n := by omega
  have q := le_of_add_le_add_left ((interior_toll g r _ k).trans ((g.point k.le).2.1.trans length))
  have pos := j.A.M.P.pos
  have ratio : 2*j.A.M.P.upper ≤ 3*j.A.M.P.lower := (limits j.s).2.2.2.2
  change ((↑(2*n+1:ℕ):Time)*j.A.M.P.lower) ≤ (n:Time)*j.A.M.P.upper at q
  have c := mul_le_mul_of_nonneg_left ratio (zero_le : (0:Time) ≤ n)
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_zero,
    NNReal.coe_ofNat,NNReal.coe_natCast] at c q pos
  push_cast at q
  have z : 0 ≤ (n:ℝ) * (j.A.M.P.lower:ℝ) := by positivity
  linarith only [c,q,pos,z]

theorem body_drift (r : MemberRun j.A x a b)
    (length : b ≤ a+(n:Time)*j.s.high)
    (safe : ∀ t ∈ Set.Icc a b, (j.A.F (j.h x t)).age.val < j.s.U-1) :
    (j.A.F (j.h x b)).age.val ≤ (j.A.F (j.h x a)).age.val + 2*n+2 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span r g length
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).val ≤ (age 0).val+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have k : (age (i+1)).val < j.s.U-1 := safe _ ⟨(g.point l).1,(g.point l).2.1⟩
      have h := (ordinary_upper m).resolve_right (fun q => k.ne q.2)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  omega

end Stage

end
end Gacs.Paper.Frontier
