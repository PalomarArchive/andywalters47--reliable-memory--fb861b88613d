module

public import Gacs.Paper.S17.RecoveryCost

/-! §17.2 → §20.2. Use the same local service at a retained word as at a switch pair. The paid wide guard contains the entire narrow test. This does not assume a switch at the old word. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

namespace Pending
variable {e : j.Pending}

def Record.window (d : e.Record e.v w v) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (start : 3*j.s.high ≤ w) : j.RecoveryWindow where
  y := e.y
  a := e.a
  u := w
  v := e.v
  guarded t time := by
    rintro ⟨z,near,bad⟩
    apply Twenty.wideWatch.clear j.r j.h e.watched (z:=z) _ time bad
    rw [Ten.in_I] at near
    simp only [Bool.false_eq_true,ite_false] at near
    unfold sweepBand
    omega
  early t h := d.earlierGuard room debt t
    (h.trans_le (add_le_add_right le_self_add _))
  past _ t h := d.earlierGuard room debt t
    (h.trans_le (add_le_add_right le_add_self _))
  stop := e.watched.2.2.2.1
  after_start _ := (mul_lt_mul_of_pos_right (by norm_num : (2:Time)<3)
    (j.M.P.pos.trans_le j.M.P.ordered)).trans_le start

end Pending

end Stage

end
end Gacs.Paper.Frontier
