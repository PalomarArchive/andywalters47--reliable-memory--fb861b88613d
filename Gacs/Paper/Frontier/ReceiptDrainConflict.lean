module

public import Gacs.Paper.Frontier.ReceiptDrainActs

/-! §18.1. A concrete conflict means an occupied pair at the actual observation in a closing window runs in reverse, jumps over a target, or duplicates one target with a different date or flag. No ordering outside the observed endpoints is requested. -/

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

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

def conflict (a b : Token) :=
  b.home < a.home ∨ a.home+1 < b.home ∨
    (b.home = a.home ∧ (a.time ≠ b.time ∨ a.bit ≠ b.bit))

/-- In the terminal-aware guard an already landed register no longer imposes a
consecutive-address condition on the next wave. All other pairs are tested. -/
def encounter (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field)
    (cut finish : Time) :=
  ∃ i u t h b c,
    within j.s i ∧ cut ≤ u ∧ t ≤ finish ∧
    PhysicalRead j.A (physical j.s fromRow intoRow i) u t ∧
    (h = i-1 ∨ h = i) ∧
    journal a j fromRow intoRow k f u h = some b ∧
    journal a j fromRow intoRow k f u (h+1) = some c ∧
    h+1 ≠ (j.s.Q:ℤ)+c.home ∧ conflict b c

theorem orderedAt {b c : Token} (ok : ¬conflict b c) : Live.Mail.Drain.Pair b c := by
  simp only [conflict,not_or] at ok
  by_cases eq : c.home = b.home
  · left
    have both := not_or.mp (fun ne => ok.2.2 ⟨eq,ne⟩)
    exact (show b.time = c.time → b.bit = c.bit → b = c from
      by cases b; cases c; simp_all) (not_not.mp both.1) (not_not.mp both.2)
  right;omega

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable (route : Route a j fromRow intoRow k f lo hi)
include route

variable {cut finish : Time}
    (start : seedSafe a j fromRow intoRow k f lo hi)
    (after : lo ≤ cut) (beforeEnd : finish ≤ hi)
    (closed : ∀ n, n < j.s.Q → ∀ u ∈ Set.Icc cut finish, j.s.growing ≤ ageAt j (fromRow n) u)
include start after beforeEnd closed

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
