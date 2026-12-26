module

public import Gacs.Paper.Gap15.ClockArmStart
public import Gacs.Paper.Gap15.ClockThaw

/-! G · §16.4 → §20.2. Before the interior clock reaches its late threshold, every exceptional call after the initial collar is within one lower-layer upper dwell of a new extension or a terminal arm, or follows a recent freeze. The predecessor cannot wrap. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time} {i : ℕ}

def disturbance (o : ℤ) (a b w v : Time) :=
  v < a+2820*j.s.high ∨
    (∃ m u, a ≤ u ∧ u ≤ v ∧ j.arose o m u ∧ v < u+2820*j.s.high) ∨
    ∃ m, j.peak o m a b w

theorem exceptional (f : Gap15.funded j.s) (inner : 0 < i ∧ i+1 < j.s.Q)
    (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (warm : j.warmRow o a b) (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (init : j.armStart o (a+2*j.s.high))
    (deep : ¬j.fresh a v) (hi : v ≤ b)
    (sw : switch j.h x v) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) (stamp : switch j.h x w) (next : Seven.nextSwitch j.h x w v)
    (bad : ¬j.ordinary x w v) :
    ¬j.crosses x w v ∧ j.tame x w v ∧ j.disturbance o a b w v := by
  obtain ⟨_,lag,edge⟩ := j.late_prior dry deep hi now next
  have wb := next.1.le.trans hi
  have rows (t) (h : t ∈ Set.Icc a b) := j.whole_until f inner warm safe low h
  have charge : j.disturbance o a b w v ∨
      (j.armStart o w ∧ ∀ y, resident j.r j.h o ⟨y,w⟩ →
        (headAt j.r j.h ⟨y,w⟩).frozen.val = 0) := by
    rcases lt_or_ge v (a+2820*j.s.high) with start|late
    · exact .inl (.inl start)
    have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    have late₀ : a+2817*j.s.high < w := by
      refine lt_of_add_lt_add_right (show a+2817*j.s.high+j.s.high < w+j.s.high from ?_)
      apply lt_of_lt_of_le _ (late.trans lag)
      rw [show a+2817*j.s.high+j.s.high = a+2818*j.s.high by ring]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    by_cases q : ∀ m u, a ≤ u → u ≤ w → j.arose o m u → u+2815*j.s.high ≤ w
    · refine .inr ⟨j.arm_positive dry init ?_ wb,fun y r =>
        j.thaw_except dry safe rows late₀ wb r q⟩
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late₀.le
    push Not at q
    obtain ⟨m,u,lo,uw,act,short⟩ := q
    refine .inl (.inr (.inl ⟨m,u,lo,uw.trans next.1.le,act,lag.trans_lt ?_⟩))
    apply (add_lt_add_left short j.s.high).trans_le
    rw [show u+2815*j.s.high+j.s.high = u+2816*j.s.high by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  by_cases member : (headAt j.r j.h ⟨x,v⟩).kind = .member
  · obtain ⟨nc,ord⟩ := j.body_switch f inner dry safe warm low deep hi now member next
    have body : (headAt j.r j.h ⟨x,w⟩).kind = .member := by
      obtain ⟨k,inQ,rfl⟩ := j.in_pitch now member
      exact ((rows w ⟨le_self_add.trans edge.le,wb⟩).2.2 k inQ).2
    refine ⟨nc,⟨fun _ => .inr body,fun c => (c (by rw [body];trivial)).elim⟩,
      charge.resolve_right (fun h => bad (ord (h.2 x ?_)))⟩
    obtain ⟨k,inQ,rfl⟩ := j.in_pitch now member
    exact j.row_resident (rows w ⟨le_self_add.trans edge.le,wb⟩) inQ
  obtain ⟨nc,back⟩ := j.arm_back dry deep hi now member stamp next
  have slow : j.tame x w v := by
    refine ⟨fun l => ?_,fun _ => member⟩
    rcases back with before|⟨new,_⟩
    · exact .inl (before.2.2.trans_lt (soft.resolve_right member))
    exact (new l).elim
  refine ⟨nc,slow,?_⟩
  rcases charge with paid|⟨positive,cold⟩
  · exact paid
  rcases back with before|⟨new,_⟩
  · have young := positive x before.1.1 before.1.2.1 before.1.2.2 before.2.1
    have off := cold x before.1
    have high : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1 := by
      have q : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U := (headAt j.r j.h ⟨x,w⟩).age.isLt
      have n := show ¬(headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1 from
        fun h => bad (.inl ⟨before.1.1,off,.inl young,h,slow.1 before.1.1⟩)
      omega
    obtain ⟨m,rfl,r⟩ := j.on_arm before.1 before.2.1
    exact .inr (.inr ⟨m,edge,wb,r,high⟩)
  obtain ⟨m,rfl,r⟩ := j.on_arm now member
  exact .inr (.inl ⟨m,v,(le_self_add.trans edge.le).trans next.1.le,le_rfl,
    ⟨r,sw,w,next,new⟩,lt_add_of_pos_right _
      (mul_pos (by norm_num) (j.M.P.pos.trans_le j.M.P.ordered))⟩)

end Stage

end
end Gacs.Paper.Frontier
