module

public import Gacs.Paper.Gap15.ClockFinishRows
public import Gacs.Paper.S17.HalfRenewal

/-! G · §16.4 → §20.2. The entire observation cone used at a late row fits the paid clear strip. At the last switch the reader sees the same row and the same midpoint age. -/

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


namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

include fs


set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem width : 400000000 ≤ j.s.Q := by
  have l : 400000000 ≤ j.s.plan.R := le_trans (by decide) fs.room
  exact l.trans (Nat.le_self_pow (by omega) _)

theorem warm_up : a+56000001*j.s.high ≤ b := by
  apply le_trans _ fs.endAt.le
  apply le_trans _ (show nearEnd j.s a ≤ EarlyStrip.margin j (nearEnd j.s a) from le_self_add)
  rw [near_end]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  have q := fs.width
  exact_mod_cast (by omega : 56000001 ≤ 2+1344*j.s.Q)

theorem scope (lo : b ≤ t) (hi : t ≤ splitEnd j.s b) :
    Nineteen.reserve j.s j.L j.h o t := by
  rintro v l u ⟨y,i,h⟩
  have date := lt_of_add_lt_add_right ((fs.warm_up.trans lo).trans_lt l)
  refine fs.dry y ?_ _ (date.trans_le le_self_add) (u.trans (add_le_add_left hi _)) h
  rw [Ten.in_I] at i
  simp only [Bool.false_eq_true,ite_false] at i
  change 10*o-1*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*o+11*(j.s.next.B:ℤ) at i
  unfold reach
  omega

theorem stamp (lo : b ≤ t) (hi : t ≤ splitEnd j.s b) (m : members j.r j.h o t) :
    ∃ z ≤ t, t < z+j.s.high ∧ candidate j.r j.h o z ∧ members j.r j.h o z ∧
      stateRow j.r j.h o z (j.s.Q/2) = stateRow j.r j.h o t (j.s.Q/2) := by
  have ready := fs.scope lo hi
  obtain ⟨z,zt,event,held⟩ := finalStamp (s:=j.s) (L:=j.L) j.ground.regular o t
  have q := (stages j.s).1
  have pos : 0 < j.s.Q := by omega
  have on : j.L.L.present (j.h o t) := by
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using! (m.2.2 _ pos).1
  have paid := ready.recent (M:=j.M) rfl rfl rfl j.ground.tests on (b:=z) (by
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using! held 0 pos)
  have old := hold_members m (fun i l => held i l z le_rfl zt)
  exact ⟨z,zt,paid,⟨event,ready.unhurt_before paid zt,old.cohort⟩,old,
    congrArg j.r.state (held (j.s.Q/2) (by omega) z le_rfl zt)⟩

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
