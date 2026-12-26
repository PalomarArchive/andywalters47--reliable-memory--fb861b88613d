module

public import Gacs.Paper.Frontier.DuetRound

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

/-- The exact pitch and lane read by wordAt, including the check half. -/
def posAt (s : Level) (r : ℕ) (p : Fin (checks s + 8))
    (k : Fin (RS.width (degree s r))) := RS.width (degree s r) * p.val + k.val

def laneAt (s : Level) (p : Fin (checks s + 8)) : Bool := if p.val < checks s then false else true

theorem digit {s : Level} {r m : ℕ} (x : Ribbon.Ink)
    (p : Fin (checks s + 8)) (k : Fin (RS.width (degree s r))) :
    Ribbon.wordAt (checks s) (degree s r) m x p k =
      x (posAt s r p k) (Slot.box m (laneAt s p)) := by
  unfold Ribbon.wordAt laneAt
  split <;> rfl

theorem Shield.column (protect : Shield e s scar) (init : j.startBirth)
    (p : Fin (checks j.s+8)) (away : Twenty.outside scar p.val)
    (k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree))) :
    Column e s (posAt j.s (Ribbon.receiver305 g).degree p k) := by
  let A := Ribbon.receiver305 g
  have cap := Post.firstCut A j e (Assembly.receiver.room g) init
  have first : members j.r j.h e.x e.u := (cap.2.1 _ le_rfl le_self_add).1
  have width := Height.width j.s A.scale
  have fit : k.val < 54*j.s.P := k.isLt.trans_eq width
  unfold posAt
  rw [congrArg (fun w => w*p.val+k.val) width]
  refine ⟨?_,first,protect.2 p.val away p.isLt k.val fit⟩
  have below : 54*j.s.P*p.val + k.val < (p.val+1)*(54*j.s.P) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p.val]
    exact Nat.add_lt_add_left fit _
  exact below.trans_le ((Nat.mul_le_mul_right _ p.isLt).trans (Height.header j.s A.scale))


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

