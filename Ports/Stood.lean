module

public import Ports.Ready
public import Ports.Current

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. **A ready row stood long before.** On a band without strikes, a row which passes the age
gate and shows a word has been whole for more than six thousand trillion passages of one read: its last capture needs that long to
bring the ages from the first body width up to the lower margin. -/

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
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a c d f s T : Time}

/-- From the last capture up to the lower margin. -/
theorem captured_long (cap : captures j.r j.h o f) (dry : j.clearBand o d T) (df : d+1000000000000*j.s.high ≤ f) (fT : f ≤ T)
    (near : 2*T ≤ 2*f+j.s.next.low) (ready : Ready j o T) :
    ∃ s, d+j.s.high ≤ s ∧ f ≤ s+900000000000*j.s.high ∧ s+6000000000000000*halfRead j.s ≤ T ∧ j.BodyStrip o s T (j.s.Q/2) := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have a0 : 900000000000*j.s.high ≤ f := by
    refine le_trans ?_ df
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self
  let a := f-900000000000*j.s.high
  have ac : a+900000000000*j.s.high = f := tsub_add_cancel_of_le a0
  have da : d+j.s.high ≤ a := by rify at df ac pos ⊢; linarith only [df,ac,pos]
  have body := after_capture cap dry ac da fT near
  refine ⟨a,da,ac.ge,?_,body⟩
  have on : j.s.Q/2 < j.s.Q := by omega
  have late : EarlyStrip.margin j a ≤ f := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ac.le
  obtain ⟨K,rise,time⟩ := body.climbs on late fT le_rfl
  have full : settleSpan j.s = 900000000000*j.s.high := settle_full j.s (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,settled⟩ := cap
  have low := (settled f le_rfl le_self_add).2
  change 4*(stateRow j.r j.h o f (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  have safe := ready.2 (j.s.Q/2) on
  simp only [Uniform.Live.safe,decide_eq_true_eq] at safe
  have up := safe.1
  change Uniform.Live.margin j.s < (stateRow j.r j.h o T (j.s.Q/2)).age.val at up
  have k46 : 70368744177664 ≤ j.s.plan.K := (by decide : 70368744177664 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have m := Nat.mul_le_mul_right j.s.Q k46
  change _ ≤ Uniform.Live.margin j.s at m
  have K' : 9200000000000000*j.s.Q ≤ K := by omega
  have K'' : (9200000000000000:ℝ)*(j.s.Q:ℝ) ≤ K := by exact_mod_cast K'
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  unfold halfRead
  rify at time ratio pos ac wide ⊢
  have p1 := mul_le_mul_of_nonneg_right K'' (NNReal.coe_nonneg j.s.low)
  have Q0 : (0:ℝ) ≤ j.s.Q := Nat.cast_nonneg _
  have p2 := mul_le_mul_of_nonneg_left ratio Q0
  nlinarith only [time,p1,p2,ac,mul_nonneg Q0 pos.le,pos]

/-- **A ready row stood long before.** -/
theorem stood (init : j.startBirth) (dry : j.clearBand o d T) (start : d+1000*arc j.s ≤ T) (ready : Ready j o T)
    (sup : Nineteen.supported j.r j.h o c T) :
    ∃ s, d+j.s.high ≤ s ∧ s+6000000000000000*halfRead j.s ≤ T ∧ j.BodyStrip o s T (j.s.Q/2) := by
  obtain ⟨one,half,big,nl⟩ := arc_sizes j
  have wide := Debit.broadWidth j
  have L := large j
  have pos : 0 < halfRead j.s := by
    rify at one half ⊢; linarith only [one,half]
  have ap : 0 < arc j.s := by
    rify at pos big ⊢; linarith only [pos,big]
  have rowT := ready.1
  obtain ⟨far,_⟩ := Gacs.Paper.Frontier.Cradle.Glass.Sender.gate_far rowT (row_mem rowT.cohort (by omega : 0 < j.s.Q)) (ready.2 0 (by omega))
  let a := T-500*arc j.s
  have at' : a+500*arc j.s = T := tsub_add_cancel_of_le (by
    refine le_trans ?_ start
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self)
  by_cases cap : ∃ f, a ≤ f ∧ f ≤ T ∧ captures j.r j.h o f
  · obtain ⟨f,af,fT,cap⟩ := cap
    obtain ⟨s,ds,_,sT,body⟩ := captured_long cap dry
      (by rify at start at' af big half one pos ⊢; linarith only [start,at',af,big,half,one,pos]) fT
      (by rify at at' af nl ap ⊢; linarith only [at',af,nl,ap]) ready
    exact ⟨s,ds,sT,body⟩
  push Not at cap
  obtain ⟨got,cT,_,link⟩ := sup
  have ca : c < a := by by_contra! le; exact cap c le cT got
  obtain ⟨X,b,owner⟩ := WorkBand.Cycle.Shelter.Duet.FirstInk.latest (g:=g) (j:=j) (row_mem rowT.cohort (by omega : 0 < j.s.Q))
  have bT := owner.2.1
  have ba : b ≤ a+halfRead j.s := by
    by_contra! late
    let q := b-halfRead j.s
    have qb : q+halfRead j.s = b := tsub_add_cancel_of_le (le_add_self.trans late.le)
    have aq : a < q := lt_of_add_lt_add_right (late.trans_eq qb.symm)
    obtain ⟨y,_,yq,qy,old⟩ := link q ⟨(ca.trans aq).le,(le_self_add.trans qb.le).trans bT⟩
    rw [two_halves] at qy
    refine owner.1.2 _ y ?_ ?_ (row_mem old.2.2 (by omega : 0 < j.s.Q))
    · refine yq.trans_lt ?_
      rw [←qb]; exact lt_add_of_pos_right _ pos
    rw [mul_assoc]
    change b ≤ y+600*halfRead j.s
    rify at qb qy pos ⊢; linarith only [qb,qy,pos]
  have f := owned init dry owner le_rfl rowT.cohort rowT.cohort
  let w := max b (d+10*j.s.high)+1202*halfRead j.s
  change Strip j o d w T at f
  have wa : w ≤ a+1300*halfRead j.s := by
    unfold w
    rcases le_total b (d+10*j.s.high) with h|h
    · rw [max_eq_right h]; rify at start at' big half pos ⊢; linarith only [start,at',big,half,pos]
    rw [max_eq_left h]; rify at ba pos ⊢; linarith only [ba,pos]
  have len : length j.s = 10000000000000000000*halfRead j.s := rfl
  obtain ⟨s,lo,hi,launch,heat⟩ := f.peak wa (by
    rw [len]; rify at at' big pos ⊢; linarith only [at',big,pos])
  rw [len] at hi
  have early : w+20000000000*j.s.high ≤ s := by
    rify at wa lo half pos ⊢; linarith only [wa,lo,half,pos]
  have st : s+400*arc j.s ≤ T := by rify at hi at' big pos ⊢; linarith only [hi,at',big,pos]
  have room : s+2*j.s.high ≤ T := by
    rify at st big half pos ⊢; linarith only [st,big,half,pos]
  obtain ⟨rows,young,calm⟩ := launched f early launch heat room
  have ds : d+j.s.high ≤ s := by
    have dw : d+10*j.s.high ≤ w := f.warm
    rify at dw early ⊢; linarith only [dw,early,NNReal.coe_nonneg j.s.high]
  rcases body_from f.dry ds room rows young with body|⟨h,sh,hT,body,high⟩
  · exact ⟨s,ds,by rify at st big pos ⊢; linarith only [st,big,pos],body⟩
  exfalso
  have far' : s+Pace.block j < h := by
    by_contra! le
    exact high (calm h sh.le le hT (body.rows h ⟨sh.le,le_rfl⟩))
  unfold Pace.block at far'
  have Mh : (⌊h⌋₊:Time) ≤ h := Nat.floor_le zero_le
  have hM := (Nat.lt_floor_add_one h).le
  have sM : s+130000000*j.s.high ≤ (⌊h⌋₊:Time) := by
    rify at far' hM one ⊢; linarith only [far',hM,one]
  have late : EarlyStrip.margin j s ≤ (⌊h⌋₊:Time) :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans sM
  have on : j.s.Q/2 < j.s.Q := by omega
  obtain ⟨K,rise,time⟩ := body.climbs on late Mh le_rfl
  have K2 : K ≤ 1 := by
    have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
    by_contra! k
    have k2 : (2:Time) ≤ K := by exact_mod_cast k
    have := mul_le_mul_of_nonneg_right k2 (zero_le (a:=j.s.low))
    rify at this time hM ratio one
    linarith only [this,time,hM,ratio,one]
  have mem := body.rows (⌊h⌋₊:Time) ⟨le_self_add.trans late,Mh⟩
  change ¬(stateRow j.r j.h o h (j.s.Q/2)).age.val+j.s.Q < j.s.U at high
  have sa : a ≤ s := le_self_add.trans (le_self_add.trans lo)
  obtain ⟨e,Me,eT,got'⟩ := f.turned_dry (early.trans (le_self_add.trans sM)) (Mh.trans hT) le_rfl mem (by omega) rowT.cohort far (by
    have next := (sizes j).2.2
    have nh : j.s.next.low ≤ j.s.next.high := (limits j.s.next).2.2.2.1
    rify at at' sa sM nl nh ap half big one pos ⊢; linarith only [at',sa,sM,nl,nh,ap,half,big,one,pos])
  exact cap e (by rify at Me sM sa one ⊢; linarith only [Me,sM,sa,one]) eT got'

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.stood
