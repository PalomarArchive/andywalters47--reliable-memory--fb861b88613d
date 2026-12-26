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

theorem dirty_state (C : calmOn j x u q) (h1 : u+2*ripeN j+5000000000000000*(j.s.Q*highN j.s) ≤ q)
    (h2 : s+5000000000000000*(j.s.Q*highN j.s) ≤ q) (len : q ≤ s+2*highN j.s.next ∨ q+200000*(j.s.Q*highN j.s) ≤ u+2*ripeN j+2*highN j.s.next) (last : q ≤ s+5*highN j.s.next-1) :
    O.known u q (bandB j) ∧ (s+ripeN j+7000000000000000*(j.s.Q*highN j.s) ≤ q+lowN j.s.next → O.known u q 0) := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  have ol := open_least j
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have fa : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have ba : backN j = 3000000000*(j.s.Q*highN j.s) := rfl
  have sw : swiftN j = shortN j+ripeN j+highN j.s := rfl
  obtain ⟨a,ha⟩ : ∃ a, a = u+57000003*highN j.s := ⟨_,rfl⟩
  obtain ⟨T,hT⟩ : ∃ T, T = s-a := ⟨_,rfl⟩
  have main (e : ℕ) (he : e = 0 ∨ e = T+swiftN j+10000*(j.s.Q*highN j.s)-lowN j.s.next)
      (hq : a+e+100000000000000*(j.s.Q*highN j.s) ≤ q) : O.known u q (bandB j) ∧ (T+swiftN j+10000*(j.s.Q*highN j.s) ≤ e+lowN j.s.next → O.known u q 0) := by
    obtain ⟨M,M0,M1,M2,M3,M4⟩ : ∃ M, e ≤ M ∧ T+10000*(j.s.Q*highN j.s) ≤ M ∧ openN j+ripeN j+5001*(j.s.Q*highN j.s) ≤ M ∧
        backN j+convN j+swiftN j+10000*(j.s.Q*highN j.s) ≤ M ∧
        (M = e ∨ M = T+10000*(j.s.Q*highN j.s) ∨ M = openN j+ripeN j+5001*(j.s.Q*highN j.s) ∨ M = backN j+convN j+swiftN j+10000*(j.s.Q*highN j.s)) := by
      exact most4 _ _ _ _
    have st := O.state (T := T) (M := M) C ha.ge (by omega) M1 M3 (by rcases M4 with h|h|h|h <;> omega) (by rcases len with h|h <;> omega) last
      (fun z _ => .inl (by omega))
    exact ⟨st.1,fun h => st.2 (by omega)⟩
  refine ⟨(main 0 (.inl rfl) (by omega)).1,fun h => (main _ (.inr rfl) (by omega)).2 (by omega)⟩

end Fullwin
end
end Gacs.Paper.SteadyBirth
