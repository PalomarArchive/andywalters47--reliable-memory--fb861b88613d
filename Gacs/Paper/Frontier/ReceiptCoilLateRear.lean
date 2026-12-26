module

public import Gacs.Paper.Frontier.ReceiptCoilLateStep

/-! §16.4. The first exterior site cannot return to the low-age class by self-birth. Such a birth sees the first or last member at the issued age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

structure Rear (j : Stage p e) (o : ℤ) (a b : Time) (i n : ℕ) (w : Time) (k : ℕ) : Prop where
  body : j.BodyStrip o a b i
  pitch : n < j.s.Q
  late : EarlyStrip.margin j a ≤ w
  low : k+4*j.s.Q=(stateRow j.r j.h o w n).age.val
  early : k < j.s.U-1

private theorem rimBack {A B : ℤ} {Q : ℕ} {d : Bool} (q : 210 ≤ Q)
    (first : A = if d then (Q:ℤ) else -1) (next : B=A-1 ∨ B=A+1)
    (dist : (B-(Q:ℤ)/2).natAbs+1=(A-(Q:ℤ)/2).natAbs) :
    0 ≤ B ∧ B < (Q:ℤ) := by
  cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] at first <;> omega

namespace Rear
variable {lo hi : Time} {d : Bool}
variable (r : Rear j o a b i n w k)
include r

theorem lower (low : w ≤ u) (high : u ≤ b)
    (now : resident j.r j.h o ⟨x,u⟩)
    (inner : innerAddr j.s (headAt j.r j.h ⟨x,u⟩).addr) :
    k+1 < (headAt j.r j.h ⟨x,u⟩).age.val := by
  have prior := age_from_inner r.body r.pitch r.late low high now inner
  have q := (stages j.s).1
  have h := r.low
  omega

theorem closed (old : w+j.s.high ≤ t) (time : t ≤ v) (hi : v ≤ b)
    (now : j.thin o (lip j.s o d) v k) : j.thin o (lip j.s o d) t k := by
  by_contra empty
  have deep : a+2*j.s.high ≤ w := by
    apply le_trans _ r.late
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 2820) zero_le) _
  obtain ⟨s,⟨lo,last⟩,y,hs,loc,dist,past⟩ :=
    j.lipBirth r.body.dry now r.early deep hi old time empty
  have first := lip_addr (d:=d) now.1 rfl
  have next := step_addr now.1 hs loc
  have inside : innerAddr j.s (headAt j.r j.h ⟨y,s⟩).addr.val := by
    unfold innerAddr
    unfold radius center at dist
    have q := (stages j.s).1
    exact rimBack q first next dist
  exact (r.lower lo (last.trans hi) hs inside).not_ge (past.trans (Nat.le_succ _))

end Rear

end
end Gacs.Paper.Frontier.Stage



