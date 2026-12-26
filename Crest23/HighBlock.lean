module

public import Gacs.Paper.Gap15.ClockPriorRun

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.FirstBlock
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 800000
variable {p : Design} {e : ℝ} (j : Stage p e) (a : Time)
def high (x : ℤ) (v : Time) :=
  priorPhase j.s a v (age j.r j.h ⟨x,v⟩ 0 - Gap15.stopAt j.s)
variable {j a} {o x y : ℤ} {w u v b : Time}
theorem high_link (l : high j a x v) (lag : u+j.s.low/4 ≤ v)
    (path : DelayLink j.r j.h ⟨y,u⟩ ⟨x,v⟩ 0 0) : high j a y u := by
  apply priorPhase.move l lag
  rcases path.2 with ⟨e,_⟩|⟨e,_⟩ <;> omega

theorem high_call (strip : j.Intact o a b) (fund : Gap15.funded j.s)
    (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (stamp : switch j.h x w) (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩) (large : high j a x v) :
    j.priorCell o a ⟨x,w⟩ ∧ high j a x w := by
  have deep := EarlyStrip.deep late
  have old := EarlyStrip.old late lag
  have begun : a ≤ w := le_self_add.trans old.le
  have limit := st.1.le.trans hi
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  have head := (j.data_eq eq 0).1
  have carry (r : resident j.r j.h o ⟨x,w⟩)
      (k : calm (headAt j.r j.h ⟨x,w⟩)) :
      j.priorCell o a ⟨x,w⟩ ∧ high j a x w := by
    have free := j.cohort_cold strip.dry strip.safe strip.held old limit r
    refine ⟨j.old_read st start wait act now r k free,priorPhase.move large ((add_le_add_left start _).trans wait) ?_⟩
    suffices (headAt j.r j.h ⟨x,v⟩).age.val ≤ (headAt j.r j.h ⟨x,w⟩).age.val+1 by
      unfold age; omega
    have bound : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U := Fin.isLt _
    by_cases top : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1
    case neg => omega
    have live := r.1
    rw [← head] at live free top ⊢
    let i := j.inputAt x u
    obtain ⟨_,_,move,_⟩ := open_motion act live now.1.1 free top
    change (j.data x v).repair.age.val ≤ (Control.cells i).center.age.val+1
    rw [← move]
    rcases march_cases (Control.cells i) i.center.2.marchWait free top with
      ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> omega
  by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
  · obtain ⟨k,on,rfl⟩ := j.in_pitch now.1 m
    have row := strip.held w ⟨begun,limit⟩
    exact carry (j.cohort_resident row on) (.inr (row.2 k on).2)
  rcases (j.arm_back strip.dry deep hi now.1 m stamp st).2 with was|⟨off,_⟩
  · exact carry was.1 (.inl (was.2.2.trans_lt (now.2.1.resolve_right m)))
  have on := (j.late_prior strip.dry deep hi now.1 st).1
  have latent : (j.data x w).kind = .latent :=
    by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩
  change j.h x u = j.h x w at eq
  have sleep : (j.inputAt x u).center.2.kind = .latent := by
    change (j.data x u).kind = .latent
    unfold data;rw [eq];exact latent
  obtain ⟨side,c,_,rule,_,_,_,_,written⟩ := act.nongerm sleep now.1.1 now.1.2.1
  have zz : (j.data x v).kind = c := congrArg (fun y : Cell j.s => y.kind) written
  obtain ⟨g,_,take⟩ := rule.2.2.resolve_left (fun h => m (zz.trans h.1))
  have cap := Gap15.receiving.cap fund take
  rw [Bool.not_not] at cap
  have low : age j.r j.h ⟨x,v⟩ 0 ≤ Gap15.stopAt j.s := by
    simp only [age,zero_mul,add_zero]
    change (j.data x v).repair.toCell.age.val ≤ _
    rw [written]
    exact cap
  have upper := priorPhase.positive large (begun.trans st.1.le)
  omega
end
end Gacs.Paper.Frontier.Stage.FirstBlock
