module

public import Gacs.Paper.S17.Pause
public import Gacs.Paper.S15.Wrap

/-! §§15.8, 16.4 → 20. Price the work-period crossing with the actual carried March timer. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (excess used)
variable {s : Level} {x y : Age s} {w v : Counter p₁}

/-- Last-age steps of a continuing member. The counter is
consumed while the age holds, or due at the actual transition. -/
def LastPrice (x y : Age s) (w v : Counter p₁) :=
  x.val = s.U-1 ∧ ((y = x ∧ v = (waitStep true w).2) ∨
    (y.val = 0 ∧ w.val = 1 ∧ v = loaded p₁))

/-- The same accounting as 15.8(c) on the other side of the
period boundary. The reset spends the final paid observation. -/
theorem LastPrice.no_cost (d : LastPrice x y w v) : excess x y w v = 0 := by
  rcases d with ⟨e,⟨rfl,rfl⟩|⟨a,k,rfl⟩⟩
  · have h := Fifteen.next_used w true
    unfold excess
    rw [(offset_zero _ _).mpr rfl]
    omega
  unfold excess
  rw [(Fifteen.cut_offset e a).1]
  norm_num [used,k,loaded,p₁,p₀]

end
end Gacs.Paper.Seventeen
