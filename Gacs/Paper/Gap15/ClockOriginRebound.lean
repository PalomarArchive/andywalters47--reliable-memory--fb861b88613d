module

public import Gacs.Paper.Gap15.ClockOriginRestart

/-! G · §19.5 → §20.2. A low first run followed by two restored dwells cannot leave this wait open unless the retiring vote splits after the interruption. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


structure After (w b u : Time) : Prop where
  before : w ≤ b
  run : e.interval (seedAt j.s w) b (j.s.Q/2)
  young : e.reserveAt b (j.s.Q/2)
  jump : b ≤ u
  close : u ≤ b+36*j.s.high
  dry : j.clearBand e.y u e.v
  time : b+62000000*j.s.high ≤ e.v

def mismatch (b u : Time) :=
  ∃ a k, u+j.s.high ≤ a ∧ a ≤ b+61000000*j.s.high ∧
    Core j.s k ∧ e.twoWarm a e.v k ∧ ∃ t, e.splitVote a t k

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem rebound (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w)
    (r : e.After w b u) (back : e.restored b u) : e.mismatch b u := by
  have band := d.guard room debt
  have two := (seed_date cost).le.trans r.before
  have start : seedAt j.s w ≤ e.u+(bridgeLimit j.s:Time)*j.s.high :=
    le_self_add.trans ((seed_date cost).le.trans (le_self_add.trans early))
  obtain ⟨c,clear,span,time,row⟩ := back
  have bc := r.jump.trans (le_self_add.trans clear)
  obtain ⟨i,core,seed⟩ := e.warm_again band f (room_of_width j.s room)
    le_rfl two r.run r.young bc span time row
  refine ⟨c,i,clear,span,core,seed,?_⟩
  exact (d.second f room (r.before.trans bc) clear r.dry seed).resolve_left
    (e.no_pair band f room debt le_rfl start two r.run r.jump clear span)

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
