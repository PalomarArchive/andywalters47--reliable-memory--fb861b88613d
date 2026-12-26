module

public import Gacs.Paper.Gap15.ClockRecoveryElection
public import Gacs.Paper.S17.TipCone
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! G · §17.2 → §20.2. If the column really went missing, a failed test must lie in its physical backward cone, clipped at both ends of the colony. The cone covers the interruption, not the whole work period. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot
namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
include q

theorem base (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (young : j.belowAtOn e.y (j.s.Q/2) b)
    (date : u ∈ Set.Icc (seedAt j.s w) b) :
    j.TipBandOn e.y i 500000000 u := by
  have core : Core j.s (j.s.Q/2) := ⟨patch_size room,le_self_add,le_self_add⟩
  rcases q.pre with h|g
  · have v := fresh _ ⟨date.1,date.2.trans h.le⟩
    exact TipBandOn.starts core (members.rowOn v.1) (core.early v.1 v.2)
  have strip := e.body f g
  refine TipBandOn.starts core (members.rowOn (strip.rows _ date)) ?_
  rcases date.2.eq_or_lt with rfl|l
  · exact young
  exact strip.low _ ⟨date.1,l⟩

theorem influence (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (young : j.belowAtOn e.y (j.s.Q/2) b)
    (cost : 3*j.s.high ≤ w)
    (on : i < j.s.Q) (date : u ∈ Set.Icc b a)
    (lost : ¬member j.A (Nineteen.place j.s e.y i) u)
    (n : ℕ) (cap : n ≤ 500000000) (time : u ≤ b+(n:Time)*(j.M.P.lower/4)) :
    ∃ m, tipIn j.s i n m ∧ ∃ z ∈ Set.Icc (seedAt j.s w) u,
      ¬guard j.M j.h (Nineteen.place j.s e.y m) z true := by
  by_contra! clear
  have old : ∀ z ∈ Set.Icc (seedAt j.s w) b, j.TipBandOn e.y i (0+n) z :=
    fun _ h => (q.base f room fresh young h).sub (by omega)
  have tests : j.testedTip e.y i (0+n) (seedAt j.s w) u :=
    fun m h => clear _ (h.relax (by omega))
  have band := tip_cone (n:=n) (m:=0) f ((seed_date cost).le.trans q.first)
    old tests date.1 time u ⟨(q.order cost).1.trans date.1,le_rfl⟩
  exact lost (band.life _ ⟨on,le_rfl,le_rfl⟩)

end Restart

end Stage.Pending

end
end Gacs.Paper.Frontier
