module

public import Gacs.Paper.Time19.Funded

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

theorem insideNarrow {s : Level} {x z : ℤ} (room : 400000000 ≤ s.plan.R)
    (l : x-9*s.B ≤ z) (r : z < x+s.next.B+9*s.B) :
    z ∈ Ten.I s.next.B x false := by
  have bound : 90*(s.B:ℤ) ≤ (s.next.B:ℤ) := by
    rw [(limits s).1,Nat.cast_mul]
    have width := spare s room
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [Ten.in_I]
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem hitsIsland (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)
    (hit : EarlyHit g e) : e.oneIsland := by
  obtain ⟨t,ut,ta,z,l,r,bad⟩ := hit
  rcases e.splitWork with dry|wet
  · have room : 400000000 ≤ j.s.plan.R := room_of_width _ (Assembly.receiver.room g)
    have scale : 6*j.s.high ≤ j.s.next.high :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num : (6:Time) ≤ 56000001) zero_le)
        (le_add_self.trans (anchor_room _ room))
    have early := ((Twenty.first j.r j.h e.event).1.trans_lt ut).trans_le
      (le_self_add : t ≤ t+2*j.s.next.high)
    have last : t ≤ e.a+3*j.s.next.high := ta.trans (add_le_add_right (scale.trans (le_mul_of_one_le_left' (by norm_num))) e.a)
    exact (dry t ⟨z,insideNarrow room l r,⟨early,last⟩,bad⟩).elim
  exact wet

theorem localShield (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)
    (fresh : Fresh g e) (entry : 3*j.s.high ≤ e.u) (dry : ¬EarlyHit g e)
    (y : ℤ) (near : j.rim e.x y) (t : Time) (lo : seedAt j.s e.u ≤ t) (hi : t ≤ e.v) :
    guard j.M j.h y t true := by
  apply Fourteen.cover
  rintro w back front ⟨z,side,bad⟩
  change t < w+4*j.s.high at back
  change w ≤ t+3*j.s.high at front
  obtain ⟨i,on,loc⟩ := near
  have low : 0 ≤ (i:ℤ)*j.s.B := by positivity
  have high : (i:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  rw [Ten.in_I,show j.M.B = j.s.B from rfl] at side
  simp only [ite_true] at side
  unfold Nineteen.place at loc
  rw [abs_le] at loc
  have l : e.x-9*j.s.B ≤ z := by omega
  have r : z < e.x+j.s.next.B+9*j.s.B := by
    rw [(limits j.s).1,Nat.cast_mul]
    omega
  rcases le_or_gt w e.u with past|post
  · have paid : e.u < w+6*j.s.high := by
      rw [←seed_date entry,show w+6*j.s.high = w+4*j.s.high+2*j.s.high by ring]
      exact add_lt_add_left (lo.trans_lt back) _
    have room := room_of_width j.s (Assembly.receiver.room g)
    exact e.before.1.2.1 z (insideNarrow room l r) w (past.trans le_self_add)
      (paid.trans_le (add_le_add_right (splitLong j.s) _)) bad
  rcases le_or_gt w (e.a+6*j.s.high) with first|funded
  · exact dry ⟨w,post,first,z,l,r,bad⟩
  have last : w ≤ e.a+2*j.s.next.high+8*j.s.high :=
    front.trans (add_le_add (hi.trans e.event.2.2.2)
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  apply fresh z l r w funded last
  rw [←j.ok.1.2]
  exact (Ten.damage_iff ..).mpr bad

end
end Gacs.Paper.Frontier.Time19
