module

public import Gacs.Paper.Frontier.DuetInGap

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

theorem separatedWindows
    (bound : ∀ i < j.s.Q, ∀ k < j.s.Q, posAge j (pitch j o i) (z+288*j.s.high) ≤
      posAge j (pitch j o k) a + 10*j.s.Q + 460) :
    ∃ l m : Fin 3, l ≠ m ∧ ∀ h, h = l ∨ h = m →
      BeforeCut (g:=g) j o a h ∨ AfterCut (g:=g) j o z h := by
  have sep (l m : Fin 3) (lt : l < m) :
      BeforeCut (g:=g) j o a l ∨ AfterCut (g:=g) j o z m := by
    by_cases before : BeforeCut (g:=g) j o a l
    · exact .inl before
    unfold BeforeCut at before
    push Not at before
    obtain ⟨k,site,early⟩ := before
    right
    intro i good
    have gap := bound i good k site
    have next := Nat.mul_le_mul_right (512*j.s.Q) (show l.val+1 ≤ m.val from lt)
    rw [Nat.succ_mul] at next
    have ready := (stages j.s).1
    unfold commit launch at early
    unfold launch
    omega
  rcases sep 0 1 (by decide) with a₀|a₁
  · rcases sep 1 2 (by decide) with b₁|b₂
    · exact ⟨0,1,by decide,by rintro _ (rfl|rfl); exact .inl a₀; exact .inl b₁⟩
    exact ⟨0,2,by decide,by rintro _ (rfl|rfl); exact .inl a₀; exact .inr b₂⟩
  have b₂ : AfterCut (g:=g) j o z 2 := by
    intro k site
    exact (a₁ k site).trans_le (by
      unfold launch
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (by decide : (1:Fin 3).val ≤ (2:Fin 3).val))) _)
  exact ⟨1,2,by decide,by rintro _ (rfl|rfl); exact .inr a₁; exact .inr b₂⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

