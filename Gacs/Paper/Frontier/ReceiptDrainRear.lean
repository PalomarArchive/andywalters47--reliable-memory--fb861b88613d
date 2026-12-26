module

public import Gacs.Paper.Frontier.ReceiptDrainWash
public import Gacs.Paper.Frontier.ReceiptWakes

/-! §18.1. Splice the disabled and relaunch windows on the same physical pair. No condition on the number or dates of other posts is required after the release. -/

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

variable {floor : Time}

theorem laterFile (line : File a j fromRow k lo hi) (later : lo ≤ floor) (stop : floor ≤ hi) :
    File a j fromRow k floor hi := by
  refine ⟨?_,line.next⟩
  intro n on
  have col := line.members n on
  exact ⟨⟨col.run.ground,stop,
    fun _ h => col.run.live _ ⟨later.trans h.1,h.2⟩,
    fun _ h => col.run.tests _ ⟨later.trans h.1,h.2⟩⟩,
    fun _ h => col.place _ ⟨later.trans h.1,h.2⟩⟩

theorem laterColumn {z : ℤ} (old : Column a j x lo hi z) (later : lo ≤ floor) (stop : floor ≤ hi) :
    Column a j x floor hi z :=
  ⟨⟨old.run.ground,stop,
    fun _ h => old.run.live _ ⟨later.trans h.1,h.2⟩,
    fun _ h => old.run.tests _ ⟨later.trans h.1,h.2⟩⟩,
    fun _ h => old.place _ ⟨later.trans h.1,h.2⟩⟩

def washedBy (s : Level) (cut : Time) := cut+17*(s.Q:Time)*s.high

theorem laterRoute (route : Route a j fromRow intoRow k f lo hi)
    (later : lo ≤ floor) (stop : floor ≤ hi) :
    Route a j fromRow intoRow k f floor hi := by
  refine ⟨laterFile a j route.sender later stop,laterFile a j route.receiver later stop,?_,
    fun u h => route.front u ⟨later.trans h.1,h.2⟩,
    fun n e u h => route.rear n e u ⟨later.trans h.1,h.2⟩,route.credit.during later le_rfl⟩
  intro n endAt
  have d := route.contact n endAt
  exact ⟨laterColumn a j d.left later stop,laterColumn a j d.right later stop,d.link,
    fun u h => d.hue u ⟨later.trans h.1,h.2⟩⟩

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
