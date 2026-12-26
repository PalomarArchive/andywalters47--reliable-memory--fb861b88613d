module

public import Ports.Turns
public import Ports.Old
public import Ports.Stays

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. The end of a period after a capture: it comes long after the capture,
the row is whole and near its cut just before it, and without a strike nearby the next word is captured later. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a b c d e p r w E A T m : Time} {M K i : ℕ}

/-- All size comparisons used below. -/
theorem sizes (j : MachineStage g) : 1 ≤ j.s.high ∧ 100000000000000000000000000000000*j.s.high ≤ halfRead j.s ∧
    10000000000000000000000000000000000000000*halfRead j.s ≤ j.s.next.high := by
  refine ⟨Shoulder.unit j,?_,Stage.passage_room j.s (Assembly.receiver.room g)⟩
  have wide := Debit.broadWidth j
  unfold halfRead
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le

/-- From a capture to the end of the period it takes more than a hundred passages. -/
theorem long_rise {q : j.RecoveryWindow} (up : WorkBand.Cycle.Shelter.Ascent q i m) :
    q.u+1000000000000000000000*halfRead j.s ≤ m := by
  by_contra! short
  have big := large j
  have wide := Debit.broadWidth j
  have drift := j.body_drift (n:=1000000000000000000000*j.s.Q) up.life (by
    push_cast; unfold halfRead at short; rw [mul_assoc]; exact short.le) (fun t h => (up.measured t h).2.1)
  have first := up.start
  have last := up.summit
  change (j.A.F (j.h (WorkBand.point j q.y i) m)).age.val ≤ _ at drift
  change ¬((j.A.F (j.h (WorkBand.point j q.y i) m)).age.val+6*j.s.Q < j.s.U) at last
  change (j.A.F (j.h (WorkBand.point j q.y i) q.u)).age.val+4223 ≤ j.s.Q at first
  omega

/-- Before the end of the period the row is whole, and shortly before it the row is old. -/
theorem old_row {q : j.RecoveryWindow} (up : WorkBand.Cycle.Shelter.Ascent q i m) (uM : q.u ≤ e) (Mm : e ≤ m)
    (near : m ≤ e+(K:Time)*halfRead j.s)
    (calm : ∀ v, smudge j.s j.L j.h q.y q.a v → v ≤ e+3*j.s.high → e ≤ v+60000000*j.s.high → False) :
    members j.r j.h q.y e ∧ j.s.U ≤ (stateRow j.r j.h q.y e (j.s.Q/2)).age.val+(2*K+203)*j.s.Q ∧
      (e < m → ∀ k < j.s.Q, (stateRow j.r j.h q.y e k).age.val+200000000001 < j.s.U) := by
  have wide := Debit.broadWidth j
  have row : members j.r j.h q.y e := by
    by_contra no
    obtain ⟨v,hit,hi,lo⟩ := (up.measured e ⟨uM,Mm⟩).2.2 no
    exact calm v hit.2 hi lo
  have run : MemberRun j.A (WorkBand.point j q.y i) e m :=
    ⟨up.life.ground,Mm,fun t h => up.life.live t ⟨uM.trans h.1,h.2⟩,fun t h => up.life.tests t ⟨uM.trans h.1,h.2⟩⟩
  have drift := j.body_drift (n:=K*j.s.Q) run (by
    push_cast; unfold halfRead at near; rw [mul_assoc]; exact near) (fun t h => (up.measured t ⟨uM.trans h.1,h.2⟩).2.1)
  have last := up.summit
  change ¬((j.A.F (j.h (WorkBand.point j q.y i) m)).age.val+6*j.s.Q < j.s.U) at last
  have site : i < j.s.Q := by have := up.core.left; have := up.core.right; omega
  refine ⟨row,?_,fun early k on => ?_⟩
  · have two := pitch_distance (n:=j.s.Q) row.2.1 (by omega : j.s.Q/2 < j.s.Q) _ site (by omega) (by omega)
    change (stateRow j.r j.h q.y e i).age.val ≤ (stateRow j.r j.h q.y e (j.s.Q/2)).age.val+_ at two
    change _ ≤ (stateRow j.r j.h q.y e i).age.val+2*(K*j.s.Q)+2 at drift
    rw [add_mul,mul_assoc]
    omega
  have one := pitch_distance (n:=j.s.Q) row.2.1 site _ on (by omega) (by omega)
  change (stateRow j.r j.h q.y e k).age.val ≤ (stateRow j.r j.h q.y e i).age.val+_ at one
  have top := up.young e ⟨uM,early⟩
  change (stateRow j.r j.h q.y e i).age.val+6*j.s.Q < j.s.U at top
  omega

/-- A smudge in the narrow window of o is a strike of its band. -/
theorem no_smudge (dry : j.clearBand o d E) {v : Time} (lo : d < v+3*j.s.high) (hi : v ≤ E+3*j.s.high)
    (hit : smudge j.s j.L j.h o r v) : False := by
  obtain ⟨y,loc,_,bad⟩ := hit
  refine dry y ?_ v lo hi bad
  rw [Ten.in_I] at loc
  simp only [Bool.false_eq_true,ite_false] at loc
  unfold Stage.reach
  have : (0:ℤ) ≤ j.s.next.B := by positivity
  omega

/-- The clean strip after an owner. -/
theorem owned (init : j.startBirth) (dry : j.clearBand o d E) (owner : LastOwner (g:=g) j o x b T) (ET : E ≤ T)
    (row : cohort j.r j.h o T) (last : cohort j.r j.h o E) :
    Strip j o d (max b (d+10*j.s.high)+1202*halfRead j.s) E := by
  refine ⟨init,dry,(le_max_right _ _).trans le_self_add,?_,last⟩
  intro v date y base old
  exact Blackout.noLate row owner dry
    (m:=15000000*j.s.Q) (by omega) ((add_le_add_left (le_max_left _ _) _).trans date.1)
    ((add_le_add_left (le_max_right _ _) _).trans date.1) date.2 (date.2.trans ET) base old

/-- **No strike near the end of the period**: the next word is captured before T. -/
theorem dry_end {q : j.RecoveryWindow} (init : j.startBirth) (dry : j.clearBand q.y d q.v)
    (owner : LastOwner (g:=g) j q.y x b q.v) (row : cohort j.r j.h q.y q.v) (far : Far j q.y q.v)
    (bu : b ≤ q.u) (dm : d+3000*halfRead j.s ≤ m) (near : q.v+2*j.s.high ≤ m+j.s.next.high)
    (up : WorkBand.Cycle.Shelter.Ascent q i m) :
    ∃ c, q.u < c ∧ c ≤ q.v ∧ captures j.r j.h q.y c := by
  obtain ⟨one,half,next⟩ := sizes j
  have pos := Damage.positive j.s
  have rise := long_rise up
  have lo : (⌊m⌋₊:Time) ≤ m := Nat.floor_le zero_le
  have hi := (Nat.lt_floor_add_one m).le
  have uM : q.u+900000000000000000000*halfRead j.s ≤ (⌊m⌋₊:Time) := by
    rify at rise hi one half pos ⊢; linarith only [rise,hi,one,half,pos]
  have dM : d+2900*halfRead j.s ≤ (⌊m⌋₊:Time) := by
    rify at dm hi one half pos ⊢; linarith only [dm,hi,one,half,pos]
  obtain ⟨mem,old,_⟩ := old_row (K:=1900) up (le_self_add.trans uM) lo
    (by push_cast; rify at hi one half pos ⊢; linarith only [hi,one,half,pos])
    (fun v hit v1 v2 => no_smudge dry (by rify at dM v2 half pos ⊢; linarith only [dM,v2,half,pos])
      (v1.trans (add_le_add_left (lo.trans up.date.2) _)) hit)
  have f := owned init dry owner le_rfl row row
  obtain ⟨c,Mc,cT,got⟩ := f.turned_dry (M:=⌊m⌋₊) (by
    rcases le_total b (d+10*j.s.high) with h|h
    · rw [max_eq_right h]; rify at dM half pos ⊢; linarith only [dM,half,pos]
    rw [max_eq_left h]; rify at bu uM half pos ⊢; linarith only [bu,uM,half,pos])
    (lo.trans up.date.2) le_rfl mem old row far (by rify at near hi one ⊢; linarith only [near,hi,one])
  exact ⟨c,by rify at Mc uM half pos ⊢; linarith only [Mc,uM,half,pos],cT,got⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.dry_end
