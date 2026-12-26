module

public import Gacs.Paper.Frontier.ReceiptCoilLateSelect

/-! §16.4. Keep the body and any arm whose first exterior position cannot be low. An excluded neighbor of a kept site must be exactly its low first exterior position. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

def kept (j : Stage p e) (o : ℤ) (k : ℕ) (l : Time) (x : ℤ) :=
  ∀ (m : ℤ), x=o+m*j.s.B → ∀ d, j.thin o (lip j.s o d) l k →
    if d then m < (j.s.Q:ℤ) else 0 ≤ m

theorem kept_body {l : Time} (on : n < j.s.Q) :
    j.kept o k l (Nineteen.place j.s o n) := by
  intro m h d _
  have B : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  have eq : (n:ℤ)=m := mul_right_cancel₀ B (add_left_cancel h)
  split <;> omega

theorem leaves_kept {l : Time} (now : resident j.r j.h o ⟨x,v⟩)
    (next : resident j.r j.h o ⟨y,u⟩) (loc : |y-x| = (j.s.B:ℤ))
    (home : j.kept o k l x) (out : ¬j.kept o k l y) :
    innerAddr j.s (headAt j.r j.h ⟨x,v⟩).addr ∧
    ∃ d, y = lip j.s o d ∧ j.thin o y l k := by
  have step := step_addr now next loc
  dsimp only at step
  unfold kept at out
  push Not at out
  obtain ⟨m,whereY,d,low,bad⟩ := out
  have B : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  have eq : (headAt j.r j.h ⟨y,u⟩).addr.val=m :=
    mul_right_cancel₀ B (add_left_cancel (next.2.2.symm.trans whereY))
  have inX := home _ now.2.2 d low
  have q := (stages j.s).1
  have e : y = lip j.s o d := by
    have index : m=(if d then (j.s.Q:ℤ) else -1) := by
      cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] at inX bad ⊢ <;> omega
    exact whereY.trans (by rw [index]; rfl)
  refine ⟨?_,d,e,e.symm ▸ low⟩
  unfold innerAddr
  cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] at inX bad <;> omega

namespace SpanRear
variable {l h : Time} (r : SpanRear j o a b i n w k l h)
include r

theorem lipOut (home : j.kept o k l x) (time : l ≤ v) (end' : v ≤ h)
    (now : j.thin o x v k) : ∀ d, x ≠ lip j.s o d := by
  intro d atLip
  have prev := r.closed r.lag time (end'.trans r.last) (d:=d) (atLip ▸ now)
  have on := home _ atLip d prev
  cases d <;> simp at on

end SpanRear

end
end Gacs.Paper.Frontier.Stage
