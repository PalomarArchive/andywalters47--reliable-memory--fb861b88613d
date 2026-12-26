module

public import Gacs.Paper.Frontier.ReceiptWaveBacking

/-! §18.1. The oriented position of the next source excludes both a premature matching echo and local disorder. The first post survives for two lower dwells no matter how often a member's program age repeats. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

theorem freshOrder {s : Level} {p : Live.Letter} {z : Live.Stamp}
    (own : ownLabel s k i z) (other : ownSlot s k (i+1) p) :
    Live.ordered k (some z) p = true ∧ p ≠ some z := by
  cases p with
  | none => exact ⟨rfl,by simp⟩
  | some b =>
    obtain ⟨o,r⟩ := own
    obtain ⟨u,v⟩ := other _ rfl
    rw [Int.natCast_add,Int.natCast_one,Live.Mail.sweep] at u v
    constructor
    · cases k <;> simp [Live.ordered,Live.near,dir] at * <;> omega
    intro eq
    cases eq
    cases k <;> simp [dir] at u <;> omega

variable (q : Quiet a j loc k f lo seed hi)
    (launch : Opened a j loc k f lo seed hi i w)
include q launch

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
