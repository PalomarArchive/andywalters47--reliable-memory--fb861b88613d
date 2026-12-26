module

public import Passage22.Clean

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 6000

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v d : Time} {x y z o : ℤ} {n k l m : ℕ} {i q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {w : Time}

theorem lift_rest (act : Control.Follows (j.inputAt x u) (j.data x v))
    (row : Nineteen.cohort j.r j.h o u)
    (visible : (headAt j.r j.h ⟨x,u⟩).kind = .member → guard j.M j.h x u true)
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (now : j.liftOK o a ⟨x,v⟩ k) (past : a < v)
    (same : j.h x u = j.h x w) (wu : w ≤ u)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ w+j.s.high)
    (res : resident j.r j.h o ⟨x,w⟩)
    (kind : calm (headAt j.r j.h ⟨x,w⟩))
    (awake : j.armStart o w)
    (old : ∀ l, j.liftOK o a ⟨x,w⟩ l → j.liftPrice t ⟨x,w⟩ l (j.calls x w))
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  have hd := (j.data_eq same k).1
  have cold : (headAt j.r j.h ⟨x,u⟩).frozen.val = 0 := by rwa [hd]
  by_cases young : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1
  · by_cases zero : (headAt j.r j.h ⟨x,w⟩).age.val = 0
    · have mem : (headAt j.r j.h ⟨x,u⟩).kind = .member := by
        rw [hd]
        exact by_contradiction fun h => zero.not_gt (awake x res.1 res.2.1 res.2.2 h)
      rw [←hd] at zero
      cases k with
      | succ k => exact j.lift_zero row act cold mem zero now same wu lag near (old _) read
      | zero =>
        obtain ⟨_,_,move⟩ := j.shift_paid 0 row act cold mem zero now.1
        have low : age j.r j.h ⟨x,v⟩ 0 ≤ 1 := by
          rcases move with h|h|h <;> have e := h.1 <;>
            simp only [age,zero,zero_mul,add_zero] at e ⊢ <;> omega
        have q := now.2.2
        have le : ((age j.r j.h ⟨x,v⟩ 0):Time)*(j.s.low/4) ≤ j.s.low/4 :=
          mul_le_of_le_one_left zero_le (by exact_mod_cast low)
        exact (past.not_ge (le_of_add_le_add_right (q.trans (add_le_add_right le _)))).elim
    have valid : eligible (headAt j.r j.h ⟨x,u⟩)
        (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [hd]
      exact ⟨res.1,free,.inl (Nat.pos_of_ne_zero zero),young,kind⟩
    exact j.lift_run act valid now same wu lag near (old _) read
  have mem := kind.body young
  have top : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1 := by
    have h : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U := Fin.isLt _
    omega
  rw [←hd] at mem top
  by_cases zero : (headAt j.r j.h ⟨x,v⟩).age.val = 0
  · cases k with
    | succ k => exact j.lift_tick act cold mem top zero now same wu lag near res (old _)
    | zero =>
      have pos := now.2.2.positive past.le
      simp only [age,zero,zero_mul,add_zero,lt_self_iff_false] at pos
  exact j.lift_end act row (visible mem) cold mem top zero now same wu lag near res (old _) read

theorem lift_arm (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.liftOK o a ⟨x,v⟩ k) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (same : j.h x u = j.h x w) (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (res : j.continuing o x w v) (jump : b+1000*j.s.high ≤ t)
    (read : j.liftOK o a ⟨x,u⟩ k → j.liftPrice b ⟨x,u⟩ k 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  have hd := (j.data_eq same k).1
  have was : resident j.r j.h o ⟨x,u⟩ := by simpa only [resident,hd] using res.1
  obtain ⟨_,_,addr,eq⟩ := arm_motion act was.1 now.1.1 out
  have dist : radius j.r j.h ⟨x,v⟩ = radius j.r j.h ⟨x,u⟩ :=
    congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm
  have move : age j.r j.h ⟨x,v⟩ k ≤ age j.r j.h ⟨x,u⟩ k+1 := by
    change (j.data x v).repair.age.val+k*j.s.U ≤
      (Control.cells (j.inputAt x u)).center.age.val+k*j.s.U+1
    rw [←eq,Control.movement,Control.marchStep]
    dsimp only
    split
    · rename_i step
      rw [(plus_age step.2.2.1).1]
      omega
    omega
  have h := res.2.2
  have early : (headAt j.r j.h ⟨x,u⟩).age.val < j.s.U - 2 := by
    rw [hd]
    exact h.trans_lt (now.2.1.resolve_right out)
  have paid := read ⟨was,.inl early,now.2.2.move lag move⟩
  have spare := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) (show j.calls x v ≤ 133 from (march_range _).2) (by decide)
  have le : age j.r j.h ⟨x,u⟩ k ≤ age j.r j.h ⟨x,v⟩ k := by
    unfold age
    rw [hd]
    exact Nat.add_le_add_right h _
  have cost : (134*age j.r j.h ⟨x,u⟩ k+67*radius j.r j.h ⟨x,u⟩)+cutCalls (headAt j.r j.h ⟨x,v⟩) (j.calls x v)+1 ≤
      (134*age j.r j.h ⟨x,v⟩ k+67*radius j.r j.h ⟨x,v⟩)+1000 := by omega
  have pay := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr cost)
    (zero_le : (0:Time) ≤ j.s.high)
  unfold liftPrice at paid ⊢
  rw [cutCalls_zero] at paid
  push_cast at pay paid ⊢
  rify at paid pay near jump ⊢
  linarith only [paid,pay,near,jump]

end Stage
end
end Gacs.Paper.Frontier
