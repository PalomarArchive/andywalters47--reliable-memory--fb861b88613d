module

public import Ports.First
public import Wait.Ages

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. After the end of a period the next word is captured before every date at
which the row is whole and well past its cut, whatever the place of the one strike. -/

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
variable {g : Goal} {j : MachineStage g} {o x X y Z : ℤ} {a b c d e p r s t u w E A T m : Time} {M K i n : ℕ}

/-- On the last whole second of a period every age is within ten colony widths of its end. -/
theorem last_row {q : j.RecoveryWindow} (up : WorkBand.Cycle.Shelter.Ascent q i m) (uM : q.u ≤ e) (Mm : e ≤ m)
    (near : m ≤ e+j.s.high) (row : members j.r j.h q.y e) :
    ∀ k < j.s.Q, j.s.U ≤ (stateRow j.r j.h q.y e k).age.val+10*j.s.Q := by
  intro k on
  have wide := Debit.broadWidth j
  have run : MemberRun j.A (WorkBand.point j q.y i) e m :=
    ⟨up.life.ground,Mm,fun t h => up.life.live t ⟨uM.trans h.1,h.2⟩,fun t h => up.life.tests t ⟨uM.trans h.1,h.2⟩⟩
  have drift := j.body_drift (n:=1) run (by rw [Nat.cast_one,one_mul]; exact near)
    (fun t h => (up.measured t ⟨uM.trans h.1,h.2⟩).2.1)
  have last := up.summit
  change ¬((j.A.F (j.h (WorkBand.point j q.y i) m)).age.val+6*j.s.Q < j.s.U) at last
  have site : i < j.s.Q := by have := up.core.left; have := up.core.right; omega
  have two := pitch_distance (n:=j.s.Q) row.2.1 on _ site (by omega) (by omega)
  change (stateRow j.r j.h q.y e i).age.val ≤ (stateRow j.r j.h q.y e k).age.val+_ at two
  change _ ≤ (stateRow j.r j.h q.y e i).age.val+2*1+2 at drift
  omega

/-- A long clean stretch after the end of the period, before the strike. -/
theorem soon_row (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time)) (row : members j.r j.h o M)
    (old : ∀ k < j.s.Q, j.s.U ≤ (stateRow j.r j.h o M k).age.val+10*j.s.Q) (long : (M:Time)+5*length j.s ≤ E) :
    ∃ c, (M:Time) ≤ c+j.s.high ∧ c < E ∧ captures j.r j.h o c := by
  by_contra! none
  have wide := Debit.broadWidth j
  obtain ⟨one,half,_⟩ := sizes j
  have ink : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk; omega
  obtain ⟨k,lo,hi,dir,eq⟩ := (bulk ink).position
  have stop := soon f early (f.patch lo hi dir) early (by
    have := old 1000 (bulk ink).site
    change j.s.U ≤ posAge j (pitch j o 1000) M+10*j.s.Q at this
    rw [eq] at this
    have : j.s.U = j.s.growing+13*j.s.Q := by unfold Level.U Level.stop; ring
    exact (by omega : j.s.growing ≤ posAge j (pitch j o (Spine.edge j.s dir k)) M)) row none
  have lenBig : 10000000000000000000*halfRead j.s = length j.s := rfl
  rw [←lenBig] at stop long
  rify at stop long half one; linarith only [stop,long,half,one]

/-- **The period ends with a strike in the band**: the next word is captured before the row T. -/
theorem struck_end {q : j.RecoveryWindow} (f : Single j q.y x X r a p d b q.v s) (bu : b ≤ q.u)
    (am : a+50*length j.s ≤ m)
    (near : q.v ≤ q.u+j.s.next.high+1000000000*halfRead j.s ∨
      (q.v+10000000000000000000000*halfRead j.s ≤ d+j.s.next.high ∧
        ∃ E, cohort j.r j.h q.y E ∧ E ≤ p ∧ p ≤ E+12000000000*halfRead j.s))
    (up : WorkBand.Cycle.Shelter.Ascent q i m) :
    ∃ c, q.u < c ∧ c ≤ q.v ∧ captures j.r j.h q.y c := by
  obtain ⟨one,half,next⟩ := sizes j
  have rise := long_rise up
  have dp := f.dp
  have pd := f.pd
  have lenBig : 10000000000000000000*halfRead j.s = length j.s := rfl
  by_cases after : d+3000*halfRead j.s ≤ m
  · refine dry_end f.init f.post f.owner f.row f.far bu after ?_ up
    rcases near with h|⟨h,_⟩
    · rify at h rise half one ⊢; linarith only [h,rise,half,one]
    rify at h after half one ⊢; linarith only [h,after,half,one]
  push Not at after
  rw [←lenBig] at am
  -- no strike shortly before a date before p
  have calm {e : Time} (ae : a+100000000*j.s.high ≤ e) (ep : e ≤ p) :
      ∀ v, smudge j.s j.L j.h q.y q.a v → v ≤ e+3*j.s.high → e ≤ v+60000000*j.s.high → False := fun v hit v1 v2 =>
    no_smudge f.before (by rify at ae v2 one ⊢; linarith only [ae,v2,one]) (v1.trans (add_le_add_left ep _)) hit
  rcases le_total m p with mp|pm
  · have lo : (⌊m⌋₊:Time) ≤ m := Nat.floor_le zero_le
    have hi := (Nat.lt_floor_add_one m).le
    have uM : q.u+900000000000000000000*halfRead j.s ≤ (⌊m⌋₊:Time) := by
      rify at rise hi half one ⊢; linarith only [rise,hi,half,one]
    have aM : a+490000000000000000000*halfRead j.s ≤ (⌊m⌋₊:Time) := by
      rify at am hi half one ⊢; linarith only [am,hi,half,one]
    have Mp := lo.trans mp
    obtain ⟨row,old,_⟩ := old_row (K:=1900) up (le_self_add.trans uM) lo
      (by push_cast; rify at hi half one ⊢; linarith only [hi,half,one])
      (calm (by rify at aM half one ⊢; linarith only [aM,half,one]) Mp)
    have uc {c : Time} (Mc : (⌊m⌋₊:Time) ≤ c+6*length j.s) : q.u < c := by
      rw [←lenBig] at Mc; rify at Mc uM half one ⊢; linarith only [Mc,uM,half,one]
    have finish (time : q.v+j.s.high+6*length j.s ≤ (⌊m⌋₊:Time)+j.s.next.high) :
        ∃ c, q.u < c ∧ c ≤ q.v ∧ captures j.r j.h q.y c := by
      obtain ⟨c,Mc,cT,got⟩ := f.gone
        (by rw [←lenBig]; rify at bu uM half one ⊢; linarith only [bu,uM,half,one])
        (by rw [←lenBig]; rify at aM half one ⊢; linarith only [aM,half,one]) Mp row old time
      exact ⟨c,uc Mc,cT,got⟩
    rcases near with h|⟨h,E,rowE,Ep,pE⟩
    · refine finish ?_
      rw [←lenBig]; rify at h uM half one ⊢; linarith only [h,uM,half,one]
    by_cases short : p ≤ (⌊m⌋₊:Time)+7*length j.s
    · refine finish ?_
      rw [←lenBig] at short ⊢; rify at h short dp half one ⊢; linarith only [h,short,dp,half,one]
    push Not at short
    obtain ⟨c,Mc,cE,got⟩ := soon_row (f.early Ep rowE) (by
        rcases le_total b (a+10*j.s.high) with h|h
        · rw [max_eq_right h]; rify at aM half one ⊢; linarith only [aM,half,one]
        rw [max_eq_left h]; rify at bu uM half one ⊢; linarith only [bu,uM,half,one]) row
      (last_row up (le_self_add.trans uM) lo (by rify at hi one ⊢; linarith only [hi,one]) row)
      (by rw [←lenBig] at short ⊢; rify at short pE half one ⊢; linarith only [short,pE,half,one])
    exact ⟨c,uc (Mc.trans (add_le_add le_rfl (by rw [←lenBig]; rify at half one ⊢; linarith only [half,one]))),
      cE.le.trans (Ep.trans f.pT),got⟩
  -- the strike comes just before the end of the period
  obtain ⟨c',eq⟩ := exists_add_of_le (show 2002*j.s.high ≤ p by
    rify at am after dp half one ⊢; linarith only [am,after,dp,half,one,NNReal.coe_nonneg a])
  rw [add_comm] at eq
  have date {e : Time} (c1 : c' ≤ e) (e1 : e ≤ c'+2*j.s.high) : q.u ≤ e ∧ e < m ∧ a+100000000*j.s.high ≤ e ∧ e ≤ p := by
    refine ⟨?_,?_,?_,?_⟩
    · rify at c1 eq rise after dp half one ⊢; linarith only [c1,eq,rise,after,dp,half,one]
    · rify at e1 eq pm one ⊢; linarith only [e1,eq,pm,one]
    · rify at c1 eq am after dp half one ⊢; linarith only [c1,eq,am,after,dp,half,one]
    rify at e1 eq one ⊢; linarith only [e1,eq,one]
  have whole {e : Time} (c1 : c' ≤ e) (e1 : e ≤ c'+2*j.s.high) := by
    obtain ⟨ue,em,ae,ep⟩ := date c1 e1
    exact old_row (K:=3001) up ue em.le (by
      push_cast; rify at c1 eq after dp half one ⊢; linarith only [c1,eq,after,dp,half,one]) (calm ae ep)
  have rows : Clear j q.y c' (c'+2*j.s.high) := fun w h =>
    ⟨(whole h.1 h.2).1,(whole h.1 h.2).2.2 (date h.1 h.2).2.1⟩
  obtain ⟨c,ec,cT,got⟩ := f.cut rows (by
      rify at eq am after dp half one ⊢; linarith only [eq,am,after,dp,half,one]) le_rfl
    (date le_self_add le_rfl).2.2.2 (by rify at eq one ⊢; linarith only [eq,one])
    (by rify at bu rise after half one ⊢; linarith only [bu,rise,eq,pm,pd,half,one,after])
    (by have := (whole (e:=c'+2*j.s.high) le_self_add le_rfl).2.1; omega)
    (by
      rcases near with h|⟨h,_⟩
      · rify at h rise eq after dp half one ⊢; linarith only [h,rise,eq,after,dp,half,one]
      rify at h eq dp half one ⊢; linarith only [h,eq,dp,half,one])
    (by rify at bu rise eq after dp half one ⊢; linarith only [bu,rise,eq,after,dp,half,one])
    (by rify at am eq after dp half one ⊢; linarith only [am,eq,after,dp,half,one])
  refine ⟨c,?_,cT,got⟩
  rify at ec rise eq after dp half one ⊢; linarith only [ec,rise,eq,after,dp,half,one]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.struck_end
