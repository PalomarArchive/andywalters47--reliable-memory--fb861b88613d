module

public import Gacs.Paper.Frontier.ReceiptCoilLatePin

/-! §16.4. The only growth-arm sites with the inward end-cell exemption are the first two exterior positions, one per side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

def lip (s : Level) (o : ℤ) (d : Bool) := o + (if d then (s.Q:ℤ) else -1)*s.B

theorem lip_addr {d : Bool} (now : resident j.r j.h o ⟨x,v⟩) (eq : x = lip j.s o d) :
    (headAt j.r j.h ⟨x,v⟩).addr.val = (if d then (j.s.Q:ℤ) else -1) := by
  have B : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  exact mul_right_cancel₀ B (add_left_cancel (now.2.2.symm.trans eq))

theorem step_addr (now : resident j.r j.h o ⟨x,v⟩)
    (next : resident j.r j.h o ⟨y,u⟩) (loc : |y-x| = (j.s.B:ℤ)) :
    let m := (headAt j.r j.h ⟨x,v⟩).addr.val
    let l := (headAt j.r j.h ⟨y,u⟩).addr.val
    l = m-1 ∨ l = m+1 := by
  have B : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  have a : x = o+(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B := now.2.2
  have b : y = o+(headAt j.r j.h ⟨y,u⟩).addr.val*j.s.B := next.2.2
  dsimp only
  rcases le_total x y with h|h
  · right
    rw [abs_of_nonneg (by omega)] at loc
    apply mul_right_cancel₀ B
    rw [add_mul,one_mul]
    omega
  left
  rw [abs_of_nonpos (by omega)] at loc
  apply mul_right_cancel₀ B
  rw [sub_mul,one_mul]
  omega

theorem lip_end {s : Level} {c : Cell s} {d g : Bool}
    (kind : c.kind = Fourteen.ext g (!d)) (law : Twelve.legal c.toHead)
    (edge : endCell d c.toHead) : c.addr.val = (if !d then (s.Q:ℤ) else -1) := by
  have h := (stages s).1
  cases d
  · have l : (s.Q:ℤ) ≤ c.addr.val ∧ c.addr.val < 2*s.Q := by
      cases g <;> simp [Twelve.legal,kind,Fourteen.ext,arm,usual] at law <;> omega
    change c.addr.val % (s.Q:ℤ) = 0 at edge
    have z := Int.emod_eq_of_lt (a:=c.addr.val-s.Q) (b:=s.Q) (by omega) (by omega)
    rw [sub_eq_add_neg,Int.add_neg_emod_self] at z
    simp only [Bool.not_false,ite_true]
    omega
  have l : -(s.Q:ℤ) ≤ c.addr.val ∧ c.addr.val < 0 := by
    cases g <;> simp [Twelve.legal,kind,Fourteen.ext,arm,usual] at law <;> omega
  change c.addr.val % (s.Q:ℤ) = (s.Q:ℤ)-1 at edge
  have z := Int.emod_eq_of_lt (a:=c.addr.val+s.Q) (b:=s.Q) (by omega) (by omega)
  rw [show c.addr.val+(s.Q:ℤ)=c.addr.val+1*(s.Q:ℤ) by rw [one_mul],Int.add_mul_emod_self_right,one_mul] at z
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  omega

end
end Gacs.Paper.Frontier.Stage

