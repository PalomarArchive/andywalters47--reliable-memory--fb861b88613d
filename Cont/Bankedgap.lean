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

/-- The bases near the target were near their turn at the hit: two periods more. -/
theorem banked_gap (C : calmOn j x (q+16*highN j.s) v) (sq : s ≤ q) (bk : ∀ z, |z-x| < (j.s.next.B:ℤ) → Banking j z (q+mendsN j) B)
    (hB : 132*(B*highN j.s) ≤ W+3168000000000000*(j.s.Q*highN j.s)) (hW : 300*W ≤ ripeN j)
    (h1 : q+2*ripeN j+W+13000000000000000*(j.s.Q*highN j.s) ≤ v) (h3 : v ≤ s+5*highN j.s.next-1) : False := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  have ol := open_least j
  have bs := bank_size j O.wide B
  have me : mendsN j = 79*highN j.s+1000000000*(j.s.Q*highN j.s) := rfl
  have re : reserveN j = 2*earlyN j+10000000002000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have fa : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have bo : bodyN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s)+2*earlyN j+8000*(j.s.Q*highN j.s) := rfl
  have ba : backN j = 3000000000*(j.s.Q*highN j.s) := rfl
  have sl : slackN j (backN j) = backN j+convN j+shortN j+3000*(j.s.Q*highN j.s)+4000000000000*(j.s.Q*highN j.s)+fallN j+bodyN j := rfl
  obtain ⟨T,hT⟩ : ∃ T, T = openN j+3000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  obtain ⟨M,M1,M2,M3,M4⟩ : ∃ M, T+slackN j (backN j) ≤ M ∧ bankN j B+bodyN j+fallN j ≤ M ∧
      convN j+shortN j+ripeN j+fallN j+bodyN j+backN j+11000*(j.s.Q*highN j.s) ≤ M ∧
      (M = T+slackN j (backN j) ∨ M = bankN j B+bodyN j+fallN j ∨
        M = convN j+shortN j+ripeN j+fallN j+bodyN j+backN j+11000*(j.s.Q*highN j.s)) := by
    exact most3 _ _ _
  exact O.gap (N := M+tailN j+ripeN j+reserveN j) (a := q+mendsN j) (T := T) (C.strip O.fund (by omega) (by rcases M4 with h'|h'|h' <;> omega))
    (by omega) hT.ge (fun z n => .inr (.inr ⟨B,bk z n,by omega⟩)) M1 M3 rfl (by rcases M4 with h'|h'|h' <;> omega)
    (by rcases M4 with h'|h'|h' <;> omega)

end Fullwin
end
end Gacs.Paper.SteadyBirth
