module

public import Gacs.Paper.Frontier.ReceiptDrainRoute

/-! §18.1. Acknowledgment is on the next physical slot with exactly the crossing edit applied. There is no forward test beyond the last receiving address. -/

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

theorem seesNext (ok : intact a j fromRow intoRow k f u) :
    let old := X (pathAt fromRow intoRow l n) u
    let pos := Drain.offset j.s l n
    Live.forward j.s old k l f = showAt j.s k (outLane j.s pos) (J u (pos+1)) ∧
      (J u (pos+1) ≠ none → ∀ p, stamped (facing j.s old k) (Drain.packet j.s k l p) =
        Drain.packet j.s k (outLane j.s pos) p) := by
  dsimp only
  rcases (Nat.succ_le_of_lt on).eq_or_lt with top|rest
  · cases l
    · have acrossEq : Drain.offset j.s false n+1 = Drain.offset j.s true (0:ℕ) := by
        simp [Drain.offset];omega
      have laneEq : outLane j.s (Drain.offset j.s false n) = true := by
        simp [outLane,Drain.offset];omega
      rw [laneEq,acrossEq,←oldBank a j ok (by omega : 0 < j.s.Q)]
      have seam := route.contact _ top
      have both := sights a j seam.left seam.right seam.link low last call
      exact ⟨checkAhead f both (seamAhead a j seam call low last),fun _ p => by
        change stamped (facing j.s (sight a j (fromRow n) u) k) _ = _
        rw [across both (seamAhead a j seam call low last)];rfl⟩
    have past : ¬within j.s (Drain.offset j.s true n+1) := by
      simp [within,Drain.offset];omega
    rw [off a j past]
    exact ⟨route.rear n top _ ⟨low,call.before.le.trans last⟩,
      fun ne => (ne rfl).elim⟩
  have aheadEq : Drain.offset j.s l n+1 = Drain.offset j.s l ((n+1:ℕ):ℤ) := by
    unfold Drain.offset;split <;> omega
  have halfEq : outLane j.s (Drain.offset j.s l n) = l := by
    cases l <;> simp [outLane,Drain.offset] <;> omega
  have line := sites a j route l
  have seen := sights a j (line.members n on) (line.members _ rest)
    (line.next _ rest) low last call
  have p : Live.Mail.place j.s k n =
      Live.Mail.place j.s k ((n+1:ℕ):ℤ)-dir k := by
    rw [Int.natCast_add,Int.natCast_one,Live.Mail.sweep,add_sub_cancel_right]
  rw [p] at seen
  rw [halfEq,aheadEq,←oldBank a j ok rest,along seen]
  refine ⟨?_,fun _ _ => rfl⟩
  cases l
  · exact afterEdge a j route.sender rest low last call
  exact forwardInside a j route.receiver rest low last call
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

