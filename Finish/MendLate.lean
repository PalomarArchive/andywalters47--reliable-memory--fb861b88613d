module

public import Finish.MendEarly
public import Finish.MendWindow
public import Finish.Calm

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.2, 20.2. A strike near the summit or after it is healed in the late window.
With the early case this gives the candidate at the end of every period whose output keeps the colony. -/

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
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : ℕ} {d t w z T : Time}
variable {init : j.startBirth} {run : GTargets.actual} {o : Bool}

/-- Before the strike and not long before the summit, or after it, every column is idle and has passed its decision. -/
theorem Stand.idle (S : Stand e init run o z) (near : t ≤ z+halfRead j.s) (ut : e.u ≤ t)
    (quiet : ¬∃ w, (completed e).window.impact w ∧ w ≤ t+3*j.s.high)
    (late : (itinerary e run init).summit ≤ t+2*halfRead j.s) (on : k < j.s.Q) :
    RecoveryWindow.idleAge j.s (9*j.s.Q) (heightAt j e.x k t) ∧
      ∃ c ∈ Set.Icc e.u t, j.s.process < heightAt j e.x k c := by
  let s := itinerary e run init
  have up := s.above
  have life := S.life near ut quiet on
  have size : 100000000000 ≤ j.s.Q := up.core.size
  obtain ⟨one,two,three⟩ := RecoveryWindow.widths j.s (size_ok g j)
  have row₀ := S.first.2.1.now.1
  rcases le_total s.summit t with st|ts
  · constructor
    · by_contra bad
      unfold RecoveryWindow.idleAge at bad
      push Not at bad
      exact (no_return init S.hit s S.link S.before row₀ on life bad.1.le bad.2.le near).not_ge st
    have top := summit_age s row₀ on (life.during le_rfl up.date.1 st)
    exact ⟨s.summit,⟨up.date.1,st⟩,by omega⟩
  have row := rows_early s quiet ut le_rfl ts
  have pivot : s.pivot < j.s.Q := Nat.lt_of_succ_lt up.core.inner.2
  have dist : heightAt j e.x s.pivot t ≤ heightAt j e.x k t+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 on _ pivot (by omega) (by omega)
  have move := j.body_drift (n:=2*j.s.Q) (up.life.during ut ts le_rfl) (late.trans (le_of_eq (by
    rw [half_eq]; push_cast; ring))) (fun w h => (up.measured w ⟨ut.trans h.1,h.2⟩).2.1)
  change heightAt j e.x s.pivot s.summit ≤ heightAt j e.x s.pivot t+2*(2*j.s.Q)+2 at move
  have high := up.summit
  change ¬heightAt j e.x s.pivot s.summit+6*j.s.Q < j.s.U at high
  have cap : heightAt j e.x s.pivot t < j.s.U := (stateRow j.r j.h e.x t s.pivot).age.isLt
  have cap' : heightAt j e.x s.pivot s.summit < j.s.U := (stateRow j.r j.h e.x s.summit s.pivot).age.isLt
  have grown : j.s.growing ≤ heightAt j e.x k t := by omega
  exact ⟨.inr (by omega),t,⟨ut,le_rfl⟩,by omega⟩

/-- The window that starts twenty dwells before a late strike. -/
def lateWindow (e : j.Task) (u v : Time) (eu : e.u ≤ u) (ve : v ≤ e.v) (far : 2*j.s.high < u) : j.RecoveryWindow where
  y := e.x
  a := e.a
  u := u
  v := v
  guarded := (completed e).window.guarded
  early t h := (completed e).window.early t (eu.trans_lt h)
  past f t h := (completed e).window.past f t (eu.trans_lt h)
  stop := (add_le_add_left ve _).trans (completed e).window.stop
  after_start _ := far

/-- **A strike near the summit or after it is healed.** -/
theorem Stand.mend_late (S : Stand e init run o z) (hit : (completed e).window.impact d) (soon : d < z+30*j.s.high)
    (late : (itinerary e run init).summit ≤ d+60000000*j.s.high) : mended e d := by
  let s := itinerary e run init
  let V := (completed e).window
  have size : 100000000000 ≤ j.s.Q := s.above.core.size
  have room := size_ok g j
  have more {x y : Time} (h : x ≤ y) : x*j.s.high ≤ y*j.s.high := mul_le_mul_of_nonneg_right h zero_le
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide : 100000000000*j.s.high ≤ halfRead j.s := by
    rw [half_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
  have settle : settleSpan j.s ≤ halfRead j.s := by
    rw [half_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast settle_width j.s) zero_le
  have far : e.u+100000000*halfRead j.s ≤ d+60000000*j.s.high := by
    refine le_trans (le_of_eq ?_) ((summit_far s).trans late)
    rw [half_eq]; push_cast; ring
  -- everything in dwells, as real numbers
  obtain ⟨u,lead⟩ : ∃ u, u+20*j.s.high = d := ⟨d-20*j.s.high,tsub_add_cancel_of_le (by
    rify at wide far pos ⊢
    have := NNReal.coe_nonneg e.u
    linarith)⟩
  have deep : e.u+4*halfRead j.s ≤ u := by
    rify at wide far pos lead ⊢
    linarith
  have eu : e.u ≤ u := le_self_add.trans deep
  have uz : u ≤ z+halfRead j.s := by
    rify at wide soon pos lead ⊢
    linarith
  have stop : d+60000000*j.s.high < z+halfRead j.s := by
    rify at wide soon pos ⊢
    linarith
  have started : settleSpan j.s ≤ u := by
    rify at settle deep pos wide ⊢
    have := NNReal.coe_nonneg e.u
    linarith
  have two : 2*j.s.high < u := by
    rify at deep pos wide ⊢
    have := NNReal.coe_nonneg e.u
    linarith
  let W := lateWindow e u (z+halfRead j.s) eu (S.inner le_rfl) two
  have quiet (w) (h : V.impact w) : u+4*j.s.high < w := by
    have close := (V.close_by hit h.2).1
    rify at close lead pos ⊢
    linarith
  have calm₀ {t : Time} (tu : t ≤ u) : ¬∃ w, V.impact w ∧ w ≤ t+3*j.s.high := fun ⟨w,h,l⟩ => by
    have q := quiet w h
    rify at q l tu pos
    linarith
  have back {t : Time} (tu : t ≤ u) (ut : u ≤ t+settleSpan j.s) : e.u ≤ t ∧ s.summit ≤ t+2*halfRead j.s := by
    have l := late
    rify at l settle deep wide lead ut pos ⊢
    constructor <;> linarith
  have idle {t : Time} (tu : t ≤ u) (ut : u ≤ t+settleSpan j.s) {k : ℕ} (on : k < j.s.Q) :=
    S.idle (tu.trans uz) (back tu ut).1 (calm₀ tu) (back tu ut).2 on
  have mark {t w : Time} (tu : t ≤ u) (ut : u ≤ t+settleSpan j.s) {k : ℕ} (on : k < j.s.Q) (tw : t ≤ w)
      (wz : w ≤ z+halfRead j.s) (more : MemberRun j.A (point j e.x k) t w) :
      (j.data (point j e.x k) w).core.val.doomed = false := by
    have old := S.life (tu.trans uz) (back tu ut).1 (calm₀ tu) on
    obtain ⟨c,hc,past⟩ := (idle tu ut on).2
    refine confined_calm init S.hit run o S.keeps S.link S.before S.first on
      ⟨j.ground,(back tu ut).1.trans tw,fun q h => ?_,fun q h => ?_⟩ wz ⟨hc.1,hc.2.trans tw⟩ past
    · rcases le_total q t with qt|tq
      · exact old.live q ⟨h.1,qt⟩
      exact more.live q ⟨tq,h.2⟩
    rcases le_total q t with qt|tq
    · exact old.tests q ⟨h.1,qt⟩
    exact more.tests q ⟨tq,h.2⟩
  have hit' : W.impact d := ⟨(lt_add_of_pos_right u (mul_pos (by norm_num) pos)).trans_eq lead,hit.2⟩
  have unhurt' : unhurt j.s j.L j.h W.y W.u := by
    intro y side t tu near bad
    change t ≤ u+3*j.s.high at tu
    change u < t+_ at near
    have edge : Fifteen.splitT Fifteen.paidIsland j.s.high ≤ 56000001*j.s.high :=
      le_self_add.trans (split_reserve j.s)
    have hurt := smudge_of (j:=j) (e:=e) (T:=u) (Gap15.affordable room) eu (uz.trans (S.inner le_rfl))
      (near.trans_le (add_le_add_right edge t)) tu ⟨y,side,bad⟩
    have ut : e.u < t := by
      rify at near edge deep wide pos ⊢
      linarith
    exact calm₀ le_rfl ⟨t,⟨ut,hurt⟩,tu⟩
  obtain ⟨i,a,b,q⟩ := @RecoveryWindow.late_input ⟨j.s.U-1-j.s.process⟩ _ _ j W d rfl (Gap15.affordable room) room
    unhurt' started hit' lead stop
    (fun t tu ut => S.rows (tu.trans uz) (calm₀ tu) (back tu ut).1 le_rfl)
    (fun t tu ut k on => (idle tu ut on).1)
    (fun t tu ut k on => mark tu ut on le_rfl (tu.trans uz)
      ((S.life (tu.trans uz) (back tu ut).1 (calm₀ tu) on).during (back tu ut).1 le_rfl le_rfl))
    (fun a eq k on _ w h more => mark (le_self_add.trans eq.le) (eq.ge.trans (add_le_add_right RecoveryWindow.two_settle a)) on h.1 h.2 more)
  obtain ⟨r,lo,hi,whole,R,clear,a,start,frame⟩ :=
    @GTargets.heals_on ⟨j.s.U-1-j.s.process⟩ g j init W i d a b q
  refine ⟨r,lo,hi,fun w h => (@wholeOn.cohort _ _ _ ⟨j.s.U-1-j.s.process⟩ _ _ _ _ (whole w h)),R,clear,a,.inr ?_,frame⟩
  rcases start with eq|eq
  · rw [←lead]
    change a+2*j.s.high = u at eq
    rw [←eq,add_assoc,←add_mul]; norm_num
  exact eq

/-- **The colony stays:** if the output keeps the colony, the end of the period has a candidate. -/
theorem stands (init : j.startBirth) (hit : e.oneIsland) (run : GTargets.actual) (o : Bool)
    (keeps : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac) :
    ∃ u : Time, u ≤ e.v ∧ e.v < u+Nineteen.lookback j.s ∧ candidate j.r j.h e.x u := by
  by_contra none
  obtain ⟨z,uz,eq,cand,after,H⟩ := last_candidate init hit none
  have S : Stand e init run o z := ⟨hit,keeps,H,Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event,uz,
    (by rw [eq,two_halves,two_mul]),cand,after⟩
  obtain ⟨d,struck,soon⟩ := S.struck
  refine S.finish struck soon ?_
  rcases lt_or_ge (d+60000000*j.s.high) (itinerary e run init).summit with early|late
  · exact mend_early init (itinerary e run init) S.first struck early
  exact S.mend_late struck soon late

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.stands
