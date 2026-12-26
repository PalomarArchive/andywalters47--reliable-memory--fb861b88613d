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

/-- Nothing is known of the ground: three periods from the last hit on, or one period from the start of the window. -/
theorem dirty_gap (C : calmOn j x u v) (h1 : u+3*ripeN j+8000000000000000*(j.s.Q*highN j.s) ≤ v)
    (h2 : s+ripeN j+8000000000000000*(j.s.Q*highN j.s) ≤ v) (h3 : v ≤ s+5*highN j.s.next-1) : False := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  have ol := open_least j
  have re : reserveN j = 2*earlyN j+10000000002000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have fa : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have bo : bodyN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s)+2*earlyN j+8000*(j.s.Q*highN j.s) := rfl
  have ba : backN j = 3000000000*(j.s.Q*highN j.s) := rfl
  have sl : slackN j (backN j) = backN j+convN j+shortN j+3000*(j.s.Q*highN j.s)+4000000000000*(j.s.Q*highN j.s)+fallN j+bodyN j := rfl
  obtain ⟨a,ha⟩ : ∃ a, a = u+57000003*highN j.s := ⟨_,rfl⟩
  obtain ⟨T,T1,T2,T3⟩ : ∃ T, openN j+3000*(j.s.Q*highN j.s) ≤ T ∧ s ≤ a+T ∧ (T = openN j+3000*(j.s.Q*highN j.s) ∨ a+T = s) := by
    rcases Nat.lt_or_ge (a+(openN j+3000*(j.s.Q*highN j.s))) s with h|h
    · exact ⟨s-a,by omega,by omega,.inr (by omega)⟩
    · exact ⟨_,le_rfl,h,.inl rfl⟩
  obtain ⟨M,M1,M2,M3,M4⟩ : ∃ M, T+slackN j (backN j) ≤ M ∧ openN j+ripeN j+5001*(j.s.Q*highN j.s)+bodyN j+fallN j ≤ M ∧
      convN j+shortN j+ripeN j+fallN j+bodyN j+backN j+11000*(j.s.Q*highN j.s) ≤ M ∧
      (M = T+slackN j (backN j) ∨ M = openN j+ripeN j+5001*(j.s.Q*highN j.s)+bodyN j+fallN j ∨
        M = convN j+shortN j+ripeN j+fallN j+bodyN j+backN j+11000*(j.s.Q*highN j.s)) := by
    exact most3 _ _ _
  exact O.gap (N := M+tailN j+ripeN j+reserveN j) (C.strip O.fund ha.ge (by rcases T3 with h|h <;> rcases M4 with h'|h'|h' <;> omega)) T2 T1
    (fun z _ => .inl (by omega)) M1 M3 rfl (by rcases T3 with h|h <;> rcases M4 with h'|h'|h' <;> omega)
    (by rcases T3 with h|h <;> rcases M4 with h'|h'|h' <;> omega)

end Fullwin
end
end Gacs.Paper.SteadyBirth
