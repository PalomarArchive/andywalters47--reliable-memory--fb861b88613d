module

public import Gacs.Paper.Gap15.ClockRecoveryCall
public import Gacs.Paper.S17.RecoveryUse
public import Gacs.Paper.Gap15.ClockVotePair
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

/-! G · §17.2 → §20.2. Apply service before asking for any long clock trace. A recovery failure is no longer a separate trace input. Require dated contrary votes, or a pitch already at its voting age on re-entry. -/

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



def panelDispute (a t : Time) :=
  ∀ panel : Ballot.Panel j, Ballot.readsFrom j panel → Ballot.conflict j panel e.y a t

def dividedAfter (b u : Time) :=
  ∃ a k, u+j.s.high ≤ a ∧ a ≤ b+61000000*j.s.high ∧
    Core j.s k ∧ e.twoWarm a e.v k ∧ ∃ t, e.splitVote a t k ∧
    (Ballot.already j e.y a ∨ e.panelDispute a t)

inductive Obstacle (w : Time) : Prop
  | first (t : Time) (cut : e.dissentAt w t e.v) (dispute : e.panelDispute (seedAt j.s w) t)
  | divide (b u : Time) (lead : w ≤ b) (jump : b ≤ u) (close : u ≤ b+36*j.s.high)
      (dry : j.clearBand e.y u e.v) (how : b = w ∨ e.After w b u) (after : e.dividedAfter b u)
  | terminal (t b u : Time) (danger : e.NearCut w t b u)

theorem sharpen (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (post : e.mismatch b u) : e.dividedAfter b u := by
  obtain ⟨a,k,s,m,c,r,t,d⟩ := post
  refine ⟨a,k,s,m,c,r,t,d,or_iff_not_imp_left.mpr fun early panel law => ?_⟩
  exact (Ballot.second law f room d).resolve_right early

theorem serviced (f : funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (work : j.restoredOnDemand) (left : e.remaining)
    (d : e.Record e.v w v) (start : 3*j.s.high ≤ w)
    (early : e.roomAt w) (what : e.Cause w) : e.Obstacle w := by
  have big := room_of_width j.s room
  have service : (d.window room left.1 start).recovery := work _ (.ongoing e d room left start early)
  have fresh := d.settled_before start
  cases what with
  | first t cut =>
      exact .first t cut (fun _ law => Ballot.first law f big d start cut)
  | divide b u before jump close dry how after =>
      exact .divide b u before jump close dry how (e.sharpen f big after)
  | terminal t b u danger => exact .terminal t b u danger
  | initial u fault =>
      exact ((e.from_wound big fresh start fault).impossible f d room left.1 start service).elim
  | service b u fault =>
      exact ((e.from_injury f big fresh start fault).impossible f d room left.1 start service).elim

end Stage.Pending

end
end Gacs.Paper.Frontier
