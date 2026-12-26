module

public import Gacs.Paper.Frontier.ReceiptCoilLateRead

/-! §16.4. The 267-dwell inward argument outside the first arm address survives contraction. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem lipStep (j : Stage p e) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (now : j.thin o x v n) (cap : n < j.s.U-1) (apart : ∀ d, x ≠ lip j.s o d)
    (lo : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u) (hi : v ≤ b)
    (time : u+267*j.s.high ≤ v) : ∃ t ∈ Set.Icc u v, ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
    |y-x| = (j.s.B:ℤ) ∧ radius j.r j.h ⟨y,t⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
    (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1 := by
  have old : a+2*j.s.high ≤ u := le_self_add.trans lo
  by_cases live : ∀ t ∈ Set.Icc (u+j.s.high) v, j.thin o x t n
  case neg =>
    push Not at live
    obtain ⟨t,d,n⟩ := live
    obtain ⟨s,su,y,r,z,k,l⟩ := j.lipBirth dry now cap old hi d.1 d.2 n
    exact ⟨s,su,y,r,z,k,l.trans (Nat.le_succ _)⟩
  have c : IntervalChecks j.M j.h x (u+j.s.high) v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t l r => (j.ground.letters _ (live t ⟨l,r⟩).1.1).1,fun t l r => ?_⟩
    have h : a+2*j.s.high < t := old.trans_lt
      ((lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)).trans_le l)
    exact (j.clear_view dry _ t h.not_ge (r.trans hi) (live t ⟨l,r⟩).1 t le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨t,l,r,off⟩ := (actualPurge j).interrupt c (by
    change u+j.s.high+266*j.s.high ≤ v
    rwa [show u+j.s.high+266*j.s.high = u+267*j.s.high by ring])
  have run := live t ⟨l,r⟩
  have t₀ : u ≤ t := le_self_add.trans l
  obtain ⟨y,res,loc,rad,age'⟩ := j.lipRead run cap apart
    (j.zero_clear f dry (lo.trans t₀) (r.trans hi)) off
  refine ⟨t,⟨t₀,r⟩,y,res,loc,?_,age'⟩
  unfold radius at rad ⊢
  rw [← j.same_address run.1 now.1]
  exact rad

end
end Gacs.Paper.Frontier.Stage
