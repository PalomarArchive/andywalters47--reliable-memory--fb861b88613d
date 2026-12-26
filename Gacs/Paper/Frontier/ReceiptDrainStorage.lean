module

public import Gacs.Paper.Frontier.ReceiptDrainOrigin
public import Gacs.Paper.Uniform.LiveFenceMail

/-! §18.1. The actual installed header budget is respected by every old stamped operand and local post, both crossing directions included. -/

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

theorem readable (ok : intact a j fromRow intoRow k f u) (i : ℤ) (l : Bool) :
    (Store.header j.s).optional.ok (showAt j.s k l (J u i)) := by
  by_cases inSlot : within j.s i
  · obtain ⟨n,b,on,rfl⟩ := splitPos a j inSlot
    have fit : (Store.header j.s).optional.ok
        (showAt j.s k b (J u (Drain.offset j.s b n))) := by
      rw [←oldBank a j ok on]
      exact storedAll a.frame j.n (j.h _ u) _ _ _
    cases current : J u (Drain.offset j.s b n) with
    | none => intro _ eq;contradiction
    | some p =>
      rw [current,Drain.showAt,Option.map_some] at fit
      exact stampedOK fit _
  rw [off a j inSlot]; intro _ eq;contradiction

theorem indexedView (ok : intact a j fromRow intoRow k f u) (i : ℤ) (l : Bool) :
    keyed j.s (showAt j.s k l (J u i)) := by
  intro z eq
  obtain ⟨p,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
  have bounds := scopedNow a j ok hit
  exact markKey ⟨bounds.start,bounds.stop⟩ _ _ _

variable (route : Route a j fromRow intoRow k f lo hi) (on : n < j.s.Q)
    (low : lo ≤ u) (last : t ≤ hi) (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
    (ok : intact a j fromRow intoRow k f u)
include route on low last call ok

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
