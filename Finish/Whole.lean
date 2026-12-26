module

public import Finish.Confined
public import Finish.Second
public import Finish.Thin

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.2, 20.2. The case left of the finish: the output keeps the colony, and the
period has no candidate in its last lookback. The rows are whole as long as no strike has come. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Caller.Field Live.Access Template
open Cradle.Glass
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : ℕ} {t w z T : Time}

/-- The output keeps the colony, z is the last candidate, and the period ends two half reads later. -/
structure Stand (e : j.Task) (init : j.startBirth) (run : GTargets.actual) (o : Bool) (z : Time) : Prop where
  hit : e.oneIsland
  keeps : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac
  link : Thrust.Between j e.x e.a z e.u z
  first : captures j.r j.h e.x e.u
  start : e.u ≤ z
  stop : z+2*halfRead j.s = e.v
  last : candidate j.r j.h e.x z
  none : ∀ c, z < c → c ≤ e.v → ¬candidate j.r j.h e.x c

variable {init : j.startBirth} {run : GTargets.actual} {o : Bool}

theorem half_eq (s : Level) : halfRead s = (s.Q:Time)*s.high := rfl

theorem Stand.before (S : Stand e init run o z) : z ≤ e.v := le_self_add.trans S.stop.le

theorem Stand.inner (S : Stand e init run o z) (h : T ≤ z+halfRead j.s) : T ≤ e.v := by
  refine h.trans (le_trans (add_le_add_right ?_ z) S.stop.le)
  rw [two_mul]; exact le_self_add

/-- The summit is far from the opening capture. -/
theorem summit_far (s : Six.Schedule (completed e).window) : e.u+((100000000*j.s.Q:ℕ):Time)*j.s.high ≤ s.summit := by
  by_contra! short
  have up := s.above
  have size := up.core.size
  have room := size_ok g j
  have grown := j.body_drift (up.life.during le_rfl up.date.1 le_rfl) short.le
    (fun t h => (up.measured t h).2.1)
  change heightAt j e.x s.pivot s.summit ≤ heightAt j e.x s.pivot e.u+2*(100000000*j.s.Q)+2 at grown
  have low := up.start
  change heightAt j e.x s.pivot e.u+4223 ≤ j.s.Q at low
  have late := up.summit
  change ¬heightAt j e.x s.pivot s.summit+6*j.s.Q < j.s.U at late
  have far : j.s.process+400000000*j.s.Q ≤ j.s.growing := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (room.trans (Nat.le_mul_of_pos_right _ p))) _
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  omega

/-- Before the summit a row is whole unless a strike was near. -/
theorem rows_early (s : Six.Schedule (completed e).window) (quiet : ¬∃ w, (completed e).window.impact w ∧ w ≤ T+3*j.s.high)
    (ut : e.u ≤ t) (tT : t ≤ T) (ts : t ≤ s.summit) : members j.r j.h e.x t := by
  by_contra bad
  obtain ⟨w,h,near,_⟩ := (s.above.measured t ⟨ut,ts⟩).2.2 bad
  exact quiet ⟨w,h,near.trans (add_le_add_left tT _)⟩

/-- **Rows are whole until the strike**, up to one half read after the last candidate. -/
theorem Stand.rows (S : Stand e init run o z) (near : T ≤ z+halfRead j.s)
    (quiet : ¬∃ w, (completed e).window.impact w ∧ w ≤ T+3*j.s.high) (ut : e.u ≤ t) (tT : t ≤ T) :
    Nineteen.cohort j.r j.h e.x t := by
  let s := itinerary e run init
  have early {t : Time} (ut : e.u ≤ t) (tT : t ≤ T) (ts : t ≤ s.summit) :=
    (rows_early s quiet ut tT ts).cohort
  rcases le_total t s.summit with ts|st
  · exact early ut tT ts
  have Tv := S.inner near
  have far := summit_far s
  have big := s.above.core.size
  have room : 112*j.s.high ≤ s.summit := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) (le_add_self.trans far)
    exact_mod_cast (show 112 ≤ 100000000*j.s.Q by omega)
  obtain ⟨c,hc⟩ : ∃ c, c+112*j.s.high = s.summit := ⟨_,tsub_add_cancel_of_le room⟩
  have uc : e.u ≤ c := by
    refine le_of_add_le_add_right (a:=112*j.s.high) (le_trans (add_le_add_right ?_ _) (far.trans hc.ge))
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (show 112 ≤ 100000000*j.s.Q by omega)
  have ha : c+110*j.s.high+2*j.s.high = s.summit := by rw [add_assoc,←add_mul]; norm_num; exact hc
  have safe₀ : j.pitchGuard e.x e.u T :=
    (completed e).window.impact_quiet S.first.1.2.1 (le_self_add : e.u ≤ e.u+2*j.s.high) Tv quiet
  refine j.thin_until (L:=0) (R:=0) (a:=c+110*j.s.high) (c:=c) (b:=T) (Gap15.affordable (size_ok g j)) (by omega)
    le_rfl (fun k on w h => safe₀ k on w ⟨uc.trans h.1,h.2⟩) ?_ ?_ ⟨?_,tT⟩
  · intro t h before
    exact early ((uc.trans le_self_add).trans h.1) h.2 (before.le.trans ha.le)
  · intro t h rows k on _ old
    refine confined_bare init S.hit run o S.keeps S.link S.before S.first on
      ⟨j.ground,uc.trans h.1,fun w hw => ?_,fun w hw => safe₀ k on w ⟨hw.1,hw.2.trans h.2⟩⟩ (h.2.trans near) old
    rcases le_total w s.summit with ws|sw
    · exact ((early hw.1 (hw.2.trans h.2) ws).2 k on).2
    exact ((rows w ⟨(le_self_add.trans ha.le).trans sw,hw.2⟩).2 k on).2
  exact (le_self_add.trans ha.le).trans st

/-- So every column lives from the opening capture. -/
theorem Stand.life (S : Stand e init run o z) (near : T ≤ z+halfRead j.s) (uT : e.u ≤ T)
    (quiet : ¬∃ w, (completed e).window.impact w ∧ w ≤ T+3*j.s.high) (on : k < j.s.Q) :
    MemberRun j.A (point j e.x k) e.u T :=
  ⟨j.ground,uT,fun _ h => ((S.rows near quiet h.1 h.2).2 k on).2,
    fun w h => (completed e).window.impact_quiet S.first.1.2.1 (le_self_add : e.u ≤ e.u+2*j.s.high)
      (S.inner near) quiet k on w h⟩

/-- A whole row after the last candidate, with clean reads, would be a new candidate. -/
theorem Stand.absurd (S : Stand e init run o z) (row : Nineteen.cohort j.r j.h e.x T) (zT : z+j.s.high ≤ T)
    (Tv : T ≤ e.v) (ready : Nineteen.reserve j.s j.L j.h e.x T) : False := by
  obtain ⟨c,cT,Tc,cand⟩ := row.latest j.ground.regular rfl rfl rfl j.ground.tests ready
  exact S.none c (lt_of_add_lt_add_right (zT.trans_lt Tc)) (cT.trans Tv) cand

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Stand.rows
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Stand.absurd
