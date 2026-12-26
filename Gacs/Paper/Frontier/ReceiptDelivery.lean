module

public import Gacs.Paper.Frontier.ReceiptFrontTap

/-! §18.1. Crossing and opening at the rear are effective writes when the destination register is vacant. The price includes the real upper dwell bound of each responding member. -/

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

private theorem unoccupied {s : Level} {z : Live.Stamp} {p : Ten.Input Card}
    (clear : p.center.mail k true f = none)
    (read : (incoming s p k true f).letter = some z)
    (dest : (p.center.here.addr - (z.target:ℤ)) * dir k ≤ 0) :
    sent s .guarded p k true f = some z := by
  simp [sent,Live.edit,Live.move,clear,Live.before,read,dest,
    show (Reading.guarded == Reading.literal) = false by rfl,
    Live.ordered,Mutation.replace]

variable {z : Live.Stamp} (r : Seam a j x y lo hi k)
include r

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
