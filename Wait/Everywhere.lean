module

public import Gacs.Paper.Frontier.ShelterBind
public import Gacs.Paper.Frontier.ShelterTrace
public import Bind22.Result

/-! CLAUDE_1, 22 December 2026. §17.2 → §20.2. The proved relight statement
covers every recovery window. In the repeated-read case of `waitTrace` it
supplies two protected launches between the two equal captures. What is left
of that case is the header those launches write. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/-- Any window recovers. The body is that of `actual.closed`. -/
theorem actual.every (run : actual) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) : e.recovery := by
  have paid := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  apply e.recover_scar paid
  apply Stage.RecoveryWindow.discharge paid init big
  apply Stage.RecoveryWindow.use_slots paid init big
  apply Stage.RecoveryWindow.after_disruption paid init big
  apply Stage.RecoveryWindow.after_charge paid init big
  intro i v a b r incident pending disrupted losses
  by_cases paid : Stage.RecoveryWindow.Spread.exposure e v a
  · by_cases edge : e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
        Stage.RecoveryWindow.Spread.late e v
    · exact run g j init e trivial incident pending disrupted losses paid edge
    obtain ⟨r₀,base⟩ := Stage.RecoveryWindow.fitRims v incident.hitSite (fun h => edge (.inl h))
    exact Stage.RecoveryWindow.Spread.repeatBound incident.toUrgent
      (Stage.paid (Assembly.receiver.room g) j) init
      (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
      (incident.toUrgent.positioned base) (fun h => edge (.inr (.inl h)))
      (fun h => edge (.inr (.inr h)))
  exact Stage.RecoveryWindow.Spread.census incident.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    incident.hitSite paid

/-- No hypothesis beyond the stage's own start. -/
theorem every_window (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : j.startBirth) (e : j.RecoveryWindow) : e.recovery :=
  relight_bound.every g j init e

end
end Gacs.Paper.Frontier.GTargets

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage Stage.Pending Stage.Ballot Loading _root_.Gacs.Paper.Frontier.WorkBand.Cycle

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Pending)

/-- `account` with the recovery premise paid. In the first case two launches
really happened, and no legal output of the old letter reached Hold. -/
def settledAccount :=
  e.remaining ∧ ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ((¬e.roomAt w ∧ ∃ u z, e.Successive u z w ∧ scar e u w ∧
      ∃ q : j.RecoveryWindow, q.y = e.y ∧ q.a = e.a ∧ q.u = u ∧ q.v = w ∧
        Shelter.Launched q ∧ ¬Forwarded g j q (e.readAt u)) ∨
     (e.roomAt w ∧ Interrupted e w ∧ scar e w e.v))

theorem settle (init : j.startBirth) (h : account g j e) : settledAccount g j e := by
  obtain ⟨left,w,v,d,start,guard,why⟩ := h
  refine ⟨left,w,v,d,start,guard,why.imp_left ?_⟩
  rintro ⟨late,u,z,next,hit,q,site,wall,first,last,launch,none'⟩
  have run : q.recovery := @GTargets.every_window g j init q
  exact ⟨late,u,z,next,hit,q,site,wall,first,last,launch run,none' run (launch run)⟩

#print axioms GTargets.every_window
#print axioms settle

end
end Gacs.Paper.Frontier.WorkBand
