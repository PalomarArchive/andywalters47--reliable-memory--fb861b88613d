module

public import Cont.Latewin

/-! **The gaps and the states of a window**, in final numbers. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {l : Bool} {s u v q q' W B : ℕ}

namespace Fullwin
variable (O : Fullwin j x o l s)
include O

theorem banked_state (C : calmOn j x (q+16*highN j.s) q') (sq : s ≤ q) (bk : ∀ z, |z-x| < (j.s.next.B:ℤ) → Banking j z (q+mendsN j) B)
    (hB : 132*(B*highN j.s) ≤ W+3168000000000000*(j.s.Q*highN j.s)) (hW : 300*W ≤ ripeN j)
    (h1 : q+ripeN j+W+7000000000000000*(j.s.Q*highN j.s) ≤ q') (len : q' ≤ q+2*ripeN j+W+13000000000000000*(j.s.Q*highN j.s))
    (last : q' ≤ s+5*highN j.s.next-1) : O.known (q+16*highN j.s) q' 0 := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  have bs := bank_size j O.wide B
  have me : mendsN j = 79*highN j.s+1000000000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have fa : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have ba : backN j = 3000000000*(j.s.Q*highN j.s) := rfl
  have sw : swiftN j = shortN j+ripeN j+highN j.s := rfl
  obtain ⟨M,M2,M3,M4⟩ : ∃ M, bankN j B ≤ M ∧ backN j+convN j+swiftN j+10000*(j.s.Q*highN j.s) ≤ M ∧
      (M = bankN j B ∨ M = backN j+convN j+swiftN j+10000*(j.s.Q*highN j.s)) := by
    exact most2 _ _
  exact (O.state (a := q+mendsN j) (T := 0) (M := M) C (by omega) (by omega) (by omega) M3 (by rcases M4 with h|h <;> omega) (by omega) last
    (fun z n => .inr (.inr ⟨B,bk z n,M2⟩))).2 (by omega)

end Fullwin
end
end Gacs.Paper.SteadyBirth
