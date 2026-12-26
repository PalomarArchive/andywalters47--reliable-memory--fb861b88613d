module

public import Gacs.Paper.Frontier.ReceiptContact

/-! §18.1. Actual adjacent pairs induce the interior and the cross-seam route. The two opposing ends use opposite directions of travel and agree on which side is landed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
variable {s : Level} {x y : ℤ} {k : Bool} {q : Ten.Input Card} {m : Rack}

def facing (s : Level) (q : Ten.Input Card) (k : Bool) :=
  edge s q.center.here (q.side k).here k (q.adjacent k)

theorem across (ok : Sees q k (Live.endAddr s k) (Live.endAddr s (!k)) m) (adj : q.adjacent k = true) :
    facing s q k = .touching := by
  have size := (stages s).1
  have diff : Live.endAddr s (!k) ≠ Live.endAddr s k + dir k := by
    cases k <;> simp only [Live.endAddr,dir,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true] <;> omega
  simp [facing,edge,ok.live,ok.neighbor,ok.sender,ok.there,adj,diff]

theorem along (ok : Sees q k (x-dir k) x m) : facing s q k = .same := by
  simp [facing,edge,ok.live,ok.neighbor,ok.sender,ok.there]

theorem checkAhead (f : Live.Field) (ok : Sees q k (Live.endAddr s k) (Live.endAddr s (!k)) m)
    (adj : q.adjacent k = true) :
    forward s q k false f = m k true f := by
  unfold forward
  rw [←facing,across ok adj,ok.rackEq];rfl

theorem checkBack (f : Live.Field) (ok : Sees q (!k) (Live.endAddr s (!k)) (Live.endAddr s k) m)
    (adj : q.adjacent (!k) = true) :
    (incoming s q k true f).letter = (m k false f).map (stamped .touching) := by
  have e : facing s q (!k) = .touching := across (m:=m) (by simpa using ok) adj
  unfold incoming
  dsimp only
  rw [←facing,e,ok.rackEq];rfl

theorem readAhead (f : Live.Field) (ok : Sees q k (x-dir k) x m) :
    forward s q k false f = m k false f := by
  unfold forward
  rw [←facing,along (s:=s) ok,ok.rackEq];rfl

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

