module

public import Gacs.Paper.Gap15.ClockOriginBand
public import Gacs.Paper.Gap15.EarlyStamp

/-! G · §19.5 → §20.2. A selected capture cannot lie before its guard margin, even if the first allowed island touches one end of the row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


namespace Record
variable {e} (d : e.Record t w v)
include d

theorem start_at (room : Lift21.wideEnough ≤ j.s.plan.R) (stop : t ≤ e.v)
    (paid : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (init : j.startBirth) : 3*j.s.high ≤ w := by
  by_contra! early
  rw [leadIn,tsub_eq_zero_of_le early.le] at paid
  have large : 400000000 ≤ p.plan.R := room_of_width j.s room
  have small : w ≤ 300000000002*j.s.high :=
    early.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have hit (i : ℕ) (on : i < j.s.Q) : ∃ x t, j.strike e.y 0 e.v x t ∧
      100*|x-Nineteen.place j.s e.y i| ≤ 9*(j.s.next.B:ℤ) := by
    by_contra fail
    apply j.early_stamp init large d.word.1.1.1.2.2 on _ small
    intro x near t time _ bad
    have loc := Ten.in_I.mp (Nineteen.test_interior on near)
    simp only [Bool.false_eq_true,ite_false] at loc
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact fail ⟨x,t,⟨by unfold reach;omega,by positivity,time.trans (add_le_add_left (d.order.trans stop) _),bad⟩,near⟩
  have sz := patch_size (s:=j.s) large
  obtain ⟨x,t,left,l⟩ := hit 0 (by omega)
  obtain ⟨y,q,right,r⟩ := hit (j.s.Q-1) (by omega)
  have close := (j.near_hit paid left right).1
  have big : 500*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  unfold Nineteen.place at l r
  rw [(limits j.s).1,Nat.cast_mul,abs_eq_max_neg] at l r
  rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul] at r
  rw [Nat.cast_zero,zero_mul] at l
  unfold Restore.near at close
  omega
end Record

theorem Record.start {e : j.Pending} (d : e.Record e.v w v)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (debt : e.unresolved)
    (init : j.startBirth) : 3*j.s.high ≤ w :=
  d.start_at room le_rfl (d.guard room debt) init

end Stage.Pending

end
end Gacs.Paper.Frontier
