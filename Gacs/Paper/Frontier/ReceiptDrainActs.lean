module

public import Gacs.Paper.Frontier.ReceiptDrainPrior

/-! §18.1. The real receiver and sender yield the disabled-step causal alternatives when the two occupied-pair tests hold at the physical read selected for this call. -/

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

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable (route : Route a j fromRow intoRow k f lo hi)
include route

variable (on : n < j.s.Q) (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
include on low last call

theorem motionAt (ok : intact a j fromRow intoRow k f u) :
    Motion j.s k l (X (pathAt fromRow intoRow l n) u) f n
      (Drain.offset j.s l n) (J u) := by
  obtain ⟨head,_,bank⟩ := coords a j route on low last call
  obtain ⟨out,seam⟩ := seesNext a j route on low last call ok
  refine ⟨scopedNow a j ok,⟨by omega,by omega⟩,rfl,head,?_,
    enters a j route on low last call ok,out,seam⟩
  rw [bank]
  exact oldBank a j ok on

theorem operandsAt (ok : intact a j fromRow intoRow k f u)
    (offClock : l = false → j.s.growing ≤ ageAt j (pathAt fromRow intoRow l n) u) :
    Operands j.s k l (X (pathAt fromRow intoRow l n) u) f n
      (Drain.offset j.s l n) (J u) := by
  have h := (coords a j route on low last call).2.1
  exact ⟨motionAt a j route on low last call ok,fun e => h.symm ▸ offClock e⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
