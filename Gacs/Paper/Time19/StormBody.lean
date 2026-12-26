module

public import Gacs.Paper.Time19.StormDwell

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

variable {g : Goal} {j : Stage (installed g) g.val} {e : j.Task} {k : ℕ}

theorem stormShield (hit : EarlyHit g e) :
    j.rimClear e.x (afterStorm e) e.v ∧ j.pitchGuard e.x (afterStorm e) e.v := by
  let q := (closedTask e).window
  have none (w : Time) (low : afterStorm e < w+4*j.s.high)
      (_upper : w ≤ e.v+3*j.s.high) (bad : smudge j.s j.L j.h e.x e.a w) : False :=
    (stormBound g e hit bad).not_ge (low.le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le) w))
  refine ⟨?_,q.watch_clear (a:=afterStorm e) ((beginAfter e).trans le_self_add) le_rfl none⟩
  rintro y ⟨i,on,near⟩ t lo hi
  apply Fourteen.cover
  rintro w low high ⟨z,side,bad⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have edge : 25*|y-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1,Nat.cast_mul]
    have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
    exact mul_le_mul (by omega) near (abs_nonneg _) (by omega)
  have close : |z-y| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B = j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  have lower := (le_self_add.trans lo.le).trans_lt low
  have upper := high.trans (add_le_add_left hi _)
  exact none w lower upper ⟨z,test_band on edge close,⟨q.early w
    (((beginAfter e).trans_lt lower).trans_le (by gcongr;norm_num)),
    upper.trans q.stop⟩,bad⟩

theorem Bridge.body (p : Bridge e k) (hit : EarlyHit g e)
    (start : afterStorm e ≤ t) (stop : t ≤ e.u+j.s.next.low) :
    members j.r j.h e.x t := by
  by_contra bad
  obtain ⟨y,impact,_,deadline⟩ :=
    (p.paid t ⟨(beginAfter e).trans start,stop⟩).2.2 fun full => bad full.plain
  exact (stormBound g e hit impact.2).not_ge (start.trans deadline)

theorem Bridge.safeCenter (p : Bridge e k) (hit : EarlyHit g e)
    (start : afterStorm e ≤ t) (stop : t < e.u+j.s.next.low) :
    j.belowAt e.x (j.s.Q/2) t := by
  have before := p.before t ⟨(beginAfter e).trans start,stop⟩
  have size := p.core.size
  have near := pitch_distance (p.body hit start stop.le).2.1
    (Nat.lt_of_succ_lt p.core.inner.2) _ (by omega : j.s.Q/2 < j.s.Q)
    p.core.left p.core.right
  unfold belowAt
  unfold beforeEnd at before
  omega

theorem Bridge.young (p : Bridge e k) (hit : EarlyHit g e) (init : j.startBirth) :
    4*heightAt j e.x (j.s.Q/2) (afterStorm e) ≤ 3*j.s.Q+17000000000 := by
  have size := p.core.size
  have room := room_of_width j.s (Assembly.receiver.room g)
  have last : afterStorm e ≤ e.u+j.s.next.low := le_self_add.trans (ageBudget e room).le
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have snap := (Twenty.captured_first j.gridline safe e.openAt e.event).2.1.now
  have initial := pitch_distance (s:=j.s) (f:=stateRow j.r j.h e.x e.u) snap.1.2.1 (by omega : j.s.Q/2 < j.s.Q)
    _ (Nat.lt_of_succ_lt p.core.inner.2) p.core.right p.core.left
  have finish := pitch_distance (p.body hit le_rfl last).2.1
    (Nat.lt_of_succ_lt p.core.inner.2) _ (by omega : j.s.Q/2 < j.s.Q)
    p.core.left p.core.right
  have old := snap.2
  change 4*(stateRow j.r j.h e.x e.u (j.s.Q/2)).age.val ≤ 3*j.s.Q at old
  have drift := j.body_drift (n:=61000000)
    (p.center.during le_rfl (beginAfter e) last) (by rw [Nat.cast_ofNat]; exact le_rfl)
    (fun y d => (p.paid y ⟨d.1,d.2.trans last⟩).2.1)
  change (stateRow j.r j.h e.x (afterStorm e) k).age.val ≤
    (stateRow j.r j.h e.x e.u k).age.val + 2*61000000+2 at drift
  change 4*(stateRow j.r j.h e.x (afterStorm e) (j.s.Q/2)).age.val ≤ _
  omega

end
end Gacs.Paper.Frontier.Time19
