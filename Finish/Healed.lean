module

public import Zero22.Outside
public import Bind22.Result

/-! CLAUDE_1, 23 December 2026. §17.2 → §20.2. The healing statement for every window and either reading of the
clock, with one conclusion: at two whole dwells soon after the strike, every column outside a window of at most 42
has lived since before the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15 Spread
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i : ℕ} {v a b r : Time}

/-- Two whole dwells soon after the strike, and the columns outside the opening alive until then. -/
def healed (e : j.RecoveryWindow) (v : Time) : Prop :=
  ∃ r, v+200*j.s.high ≤ r ∧ r+2*j.s.high ≤ v+60000000*j.s.high ∧
    (∀ w ∈ Set.Ico r (r+2*j.s.high), wholeOn j.r j.h e.y w) ∧ e.framed v r

/-- The exterior is held up to the clearance date, and an addressed member of that date up to r. -/
theorem Urgent.keeps_frame (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (hit : ∃ k < j.s.Q, e.scar k) (after : e.settledBy v r) : e.framed v r := by
  obtain ⟨R,cover,room⟩ := clear_rims q.core.size hit
  have av : a+2*j.s.high ≤ v := q.land.near.le.trans q.land.drySide.le
  have bound : v+51190*j.s.high ≤ v+1529000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen := q.held_exterior f init big cover room bound
  have date : v+51190*j.s.high ∈ Set.Icc a e.v :=
    ⟨le_self_add.trans (av.trans le_self_add),bound.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans q.room.le)⟩
  refine ⟨R,fun k on o => cover k on o,a,q.land.dates,fun k on o w h => ?_⟩
  have run := q.flank_run cover ⟨on,o⟩ date seen
  rcases le_total w (v+51190*j.s.high) with old|new
  · exact run.live w ⟨h.1,old⟩
  exact after k on (run.live _ ⟨date.1,le_rfl⟩) (q.still_at f on run) w ⟨new,h.2⟩

theorem Urgent.no_scar_healed (q : e.Urgent i v a b) (f : funded j.s) (none : ∀ k < j.s.Q, ¬e.scar k) :
    e.healed v := by
  let t := v+60000000*j.s.high
  have safe : j.pitchGuard e.y a t := by
    intro k g w h
    exact e.outside_scar g (q.land.starts.trans
      (q.land.near.ge.trans (add_le_add_left h.1 _))) (h.2.trans q.room.le) (none k g)
  have old : j.warmRowOn e.y a t := by
    intro w h pre
    exact (q.land.base w ⟨h.1,pre.le.trans q.land.near.le⟩).1
  have length : v+200*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have first := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
  have all (w) (h : w ∈ Set.Icc a t) := j.whole_untilOn f q.core.inner old safe
    (fun _ g => (q.pre_end ⟨g.1,g.2.le⟩).below) h
  exact ⟨v+200*j.s.high,le_rfl,length,fun w h =>
    (all w ⟨first.trans (le_self_add.trans h.1),h.2.le.trans length⟩).whole,
    q.framed (T:=t) ⟨0,0,le_rfl,by omega,by omega,by omega⟩ (fun k on _ => none k on)
      (fun k on _ w h => ((all w h).whole.2.2 k on).2) (le_self_add.trans length)⟩

theorem Urgent.healed (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (l : e.lit v) : e.healed v := by
  by_cases hit : ∃ k < j.s.Q, e.scar k
  · obtain ⟨r,lo,hi,whole,out⟩ := l
    exact ⟨r,lo,hi,whole,out.elim id (q.keeps_frame f init big hit)⟩
  exact q.no_scar_healed f fun k on s => hit ⟨k,on,s⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
noncomputable section

/-- **Every window heals, with either reading of the clock.** -/
theorem heals_on [Gacs.Paper.Frontier.Shift] (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) {i : ℕ} {v a b : Time} (q : e.Urgent i v a b) : e.healed v := by
  have paid := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  refine q.healed paid init big ?_
  suffices all : e.recovery from all q
  apply e.recover_scar paid
  apply Stage.RecoveryWindow.discharge paid init big
  apply Stage.RecoveryWindow.use_slots paid init big
  apply Stage.RecoveryWindow.after_disruption paid init big
  apply Stage.RecoveryWindow.after_charge paid init big
  intro i v a b r incident pending disrupted losses
  by_cases paid : Stage.RecoveryWindow.Spread.exposure e v a
  · by_cases edge : e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
        Stage.RecoveryWindow.Spread.late e v
    · exact relight_on g j init e trivial incident pending disrupted losses paid edge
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

end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.heals_on
