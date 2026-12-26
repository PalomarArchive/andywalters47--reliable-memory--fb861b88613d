module

public import Gacs.Paper.Gap15.RimLast

/-! §20.2. The reset interval is early enough to obtain a true anchored capture before a second pass could begin. This uses only the lower cost already paid before the high centre and the two-period task limit. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)


theorem anchored {z : Time} (room : 400000000 ≤ j.s.plan.R)
    (lower : u+j.s.next.low ≤ b)
    (upper : t ≤ u+2*j.s.next.high)
    (anchor : b < z+j.s.high)
    (lag : v+(allowance j.s:Time)*j.s.high < t) :
    v+900000000004*j.s.high ≤ z+j.s.next.high := by
  have price := fits j.s room
  rw [← NNReal.coe_le_coe] at lower upper price ⊢
  rw [← NNReal.coe_lt_coe] at anchor lag
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] at *
  linarith only [lower,upper,price,anchor,lag]

theorem duration (s : Level) (room : 400000000 ≤ s.plan.R) :
    900000000004 ≤ allowance s := by
  have q := wide_row s room
  have enough := (sizes s room).1
  unfold allowance
  omega

theorem lifted {z : Time} (room : 400000000 ≤ j.s.plan.R)
    (r : v+(allowance j.s:Time)*j.s.high < z) :
    v+900000000004*j.s.high < z :=
  lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast duration j.s room) zero_le)) r

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

