module

public import Gacs.Paper.Gap15.ClockRefuge
public import Gacs.Paper.S17.PatchExtend

/-! G · §16.4 → §20.2. One billion columns cover the entire proposed sixty-million-dwell restart. Count real changes at a surviving column in the direction needed to exclude clock rollback. -/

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

theorem cone_price (s : Level) : 62000000*s.high ≤ (↑(1000000000:ℕ):Time)*(s.low/4) := by
  have ratio : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,
    NNReal.coe_natCast] at ratio ⊢
  norm_num
  linarith only [ratio,NNReal.coe_nonneg s.low]

theorem retreat (r : MemberRun j.A x a b)
    (length : b ≤ a+(n:Time)*j.s.high)
    (safe : ∀ t ∈ Set.Icc a b, (j.A.F (j.h x t)).age.val < j.s.U-1) :
    (j.A.F (j.h x a)).age.val ≤ (j.A.F (j.h x b)).age.val + 2*n+2 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span r g length
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age 0).val ≤ (age i).val+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have k : (age i).val < j.s.U-1 := safe _
        ⟨(g.point (Nat.le_of_succ_le l)).1,(g.point (Nat.le_of_succ_le l)).2.1⟩
      have h := (ordinary_upper (reverse_amount m)).resolve_right (fun q => k.ne q.2)
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  omega

end Stage

end
end Gacs.Paper.Frontier
