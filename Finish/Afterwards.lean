module

public import Finish.Struck
public import Gacs.Paper.S17.ScarArea

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.2, 20.2. After the colony has healed only the columns that the strike emptied
can carry marks, at most 42 of them. So the row stays whole for the rest of a half read, and there is a candidate. -/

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

/-- Two whole dwells soon after the strike at d, and at most 42 columns that did not live until then. -/
def mended (e : j.Task) (d : Time) : Prop :=
  ∃ r, d+200*j.s.high ≤ r ∧ r+2*j.s.high ≤ d+60000000*j.s.high ∧
    (∀ w ∈ Set.Ico r (r+2*j.s.high), Nineteen.cohort j.r j.h e.x w) ∧
    ∃ R : Rims j.s, (∀ k < j.s.Q, k < R.L ∨ R.R ≤ k → ¬(completed e).window.scar k) ∧
      ∃ a, (a+2*j.s.high = e.u ∨ a+22*j.s.high = d) ∧ ∀ k < j.s.Q, k < R.L ∨ R.R ≤ k →
        ∀ w ∈ Set.Icc a r, member j.A (Nineteen.place j.s e.x k) w

/-- **A healed colony that keeps its letter reaches another candidate.** -/
theorem Stand.finish (S : Stand e init run o z) (hit : (completed e).window.impact d) (soon : d < z+30*j.s.high)
    (heal : mended e d) : False := by
  obtain ⟨r,dr,rd,whole,R,clear,a,start,frame⟩ := heal
  have size : 100000000000 ≤ j.s.Q := (itinerary e run init).above.core.size
  have wide : 100000000000*j.s.high ≤ halfRead j.s := by
    rw [half_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
  have more {x y : Time} (h : x ≤ y) : x*j.s.high ≤ y*j.s.high := mul_le_mul_of_nonneg_right h zero_le
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have rT : r+2*j.s.high ≤ z+halfRead j.s := by
    refine rd.trans ((add_le_add_left soon.le _).trans ?_)
    rw [add_assoc,←add_mul]
    exact add_le_add_right ((more (by norm_num)).trans wide) _
  have Tv := S.inner (le_refl (z+halfRead j.s))
  obtain ⟨c,hc⟩ : ∃ c, c+110*j.s.high = r :=
    ⟨_,tsub_add_cancel_of_le (((more (by norm_num)).trans le_add_self).trans dr)⟩
  have dc : d+20*j.s.high ≤ c := by
    refine le_of_add_le_add_right (a:=110*j.s.high) (le_trans ?_ (dr.trans hc.ge))
    rw [add_assoc,←add_mul]
    exact add_le_add_right (more (by norm_num)) _
  have ud : e.u ≤ d := hit.1.le
  have dr' : d ≤ r := le_self_add.trans dr
  have row := j.thin_until (L:=R.L) (R:=R.R) (a:=r) (c:=c) (b:=z+halfRead j.s) (t:=z+halfRead j.s) (o:=e.x)
    (Gap15.affordable (size_ok g j)) (by
      have q := R.ends
      have two : 2*delta = 42 := by decide
      omega) hc.le
    ((completed e).window.after_impact hit dc Tv)
    (fun t h before => whole t ⟨h.1,before⟩) (by
      intro t h rows k on out old
      have live (w) (hw : w ∈ Set.Icc e.u t) : member j.A (point j e.x k) w := by
        rcases le_total r w with rw|wr
        · exact ((rows w ⟨rw,hw.2⟩).2 k on).2
        rcases le_total a w with aw|wa
        · exact frame k on out w ⟨aw,wr⟩
        rcases start with first|lead
        · exact ((lt_add_of_pos_right a (mul_pos (by norm_num) pos)).trans_eq first).not_ge (hw.1.trans wa) |>.elim
        have ad : a+3*j.s.high ≤ d := (add_le_add_right (more (by norm_num)) _).trans lead.le
        have az : a ≤ z+halfRead j.s := (le_self_add.trans ad).trans (dr'.trans (le_self_add.trans rT))
        refine ((S.rows az (fun ⟨c,also,close₀⟩ => ?_) hw.1 wa).2 k on).2
        have close := ((completed e).window.close_by hit also.2).1
        have up := (lead.trans_lt close).trans_le (add_le_add_left close₀ _)
        rw [add_assoc,←add_mul] at up
        exact up.not_ge (add_le_add_right (more (by norm_num)) _)
      exact confined_bare init S.hit run o S.keeps S.link S.before S.first on
        ⟨j.ground,(ud.trans (le_self_add.trans dc)).trans h.1,live,fun w hw =>
          (completed e).window.outside_scar on (hw.1.trans le_self_add) ((hw.2.trans h.2).trans Tv)
            (clear k on out)⟩ h.2 old) ⟨le_self_add.trans rT,le_rfl⟩
  refine S.absurd row (add_le_add_right ((by simpa using more (show (1:Time) ≤ 100000000000 by norm_num) :
    j.s.high ≤ _).trans wide) _) Tv ?_
  intro t near tT bad
  have hurt := smudge_of (Gap15.affordable (size_ok g j)) (S.start.trans le_self_add) Tv near tT bad
  have close := ((completed e).window.close_by hit hurt).2
  have up := near.trans (add_lt_add_left (close.trans (add_lt_add_left soon _)) _)
  have low := (add_le_add_right wide z).trans_lt up
  rw [add_assoc,add_assoc,←add_mul,←add_mul] at low
  exact low.not_ge (add_le_add_right (more (by norm_num)) _)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Stand.finish
