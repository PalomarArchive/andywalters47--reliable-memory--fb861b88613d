module

public import Survey23.Result
public import Gacs.Paper.Frontier.DuetOwnerLag
public import Gacs.Paper.Frontier.DuetLatest

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

open Spine.Passage.Chain
variable {T E : Time}
private theorem freshStamp (init : j.startBirth) (dry : j.clearBand o d T)
    (owner : LastOwner (g:=g) j o x b T)
    (modern : d+10*j.s.high+12000000000*halfRead j.s ≤ T)
    (fresh : d+60000000*j.s.high ≤ b ∧ T ≤ b+j.s.next.high)
    (report : SurveyAt (g:=g) j o b d T)
    (endAt : E+11000000000*halfRead j.s = T) :
    ∃ c, d+3*j.s.high ≤ c ∧ c < E ∧ T ≤ c+j.s.next.high ∧ captures j.r j.h o c ∧ linkedDates j.r j.h o c E := by
  have size := Span.wide j
  have pos := Damage.positive j.s
  have big := Stage.passage_room j.s (Assembly.receiver.room g)
  have old := report.1
  obtain ⟨r,er⟩ := exists_add_of_le (show 12000000000000*j.s.high ≤ E by
    rify at size pos old endAt ⊢;linarith only [size,pos,old,endAt,NNReal.coe_nonneg b])
  rw [add_comm] at er
  have dx : d+10*j.s.high+1202*halfRead j.s ≤ r := by
    rify at er endAt modern pos size ⊢;linarith only [er,endAt,modern,pos,size]
  have bx : b+1203*halfRead j.s ≤ r := by
    rify at er endAt old pos size ⊢;linarith only [er,endAt,old,pos,size]
  have bx' : b+1202*halfRead j.s ≤ r :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans bx
  have rE := le_self_add.trans er.ge
  have ET := le_self_add.trans endAt.le
  obtain ⟨t,⟨rt,te⟩,cand⟩ := report.2 _ dx bx' ((add_le_add_left rE _).trans endAt.le)
  have te' := te.trans er.ge
  have tt := te'.trans ET
  have own : LastOwner (g:=g) j o x b t :=
    ⟨owner.1,(le_self_add.trans bx).trans rt,fun y p pt => owner.2.2 y p (pt.trans tt)⟩
  · obtain ⟨c,bc,ct,stamp,rows⟩ := youngHome init dry own (by have earlier := fresh.1;rify at earlier pos ⊢;linarith only [earlier,pos]) (bx.trans rt) tt cand.2.2
    have low : d+3*j.s.high ≤ c := by
      apply le_trans _ bc
      have h := fresh.1
      rify at h pos ⊢;linarith only [h,pos]
    refine ⟨c,low,ct.trans_le te',fresh.2.trans (add_le_add_left bc _),stamp,finishLink report endAt stamp ?_⟩
    intro v cv ve early
    have cost : v ≤ b+1203*halfRead j.s := by
      rcases early with r|r
      · have late := fresh.1
        rify at pos late r ⊢;linarith only [pos,late,r]
      exact r
    apply Nineteen.cohort.link (M:=j.M) stamp.1 j.ground.regular rfl rfl rfl j.ground.tests
    · exact fun z hz => rows z hz.1 (hz.2.trans cost)
    intro w ww
    have late := ww.1
    apply Recall.reserve dry _ (ww.2.trans (ve.trans ET))
    have delay : d+56000001*j.s.high ≤ b := by
      have pre := fresh.1
      rify at pre pos ⊢;linarith only [pre,pos]
    exact delay.trans (bc.trans late)

/-- A sender already owned well before the hit has a real linked capture
before the hit, even when the guard stretches back to time zero. -/
theorem anteStamp {p₀ : ℤ} (init : j.startBirth) (near : |o-e.x| ≤ (j.s.next.B:ℤ))
    (loc : j.reach o p₀) (fault : j.h p₀ z ∈ j.L.L.bad)
    (debt : e.v+9000000000000000000000*halfRead j.s < z+3*j.s.high+j.s.next.high)
    (endAt : z+500*halfRead j.s ≤ T) (prior : T < e.v)
    (mem : belonging j.A o y T) (owner : LastOwner (g:=g) j o X b T)
    (old : b+13000000000*halfRead j.s ≤ z) :
    ∃ d c E t, j.clearBand o d t ∧ d+3*j.s.high ≤ c ∧ c < E ∧
      E+11000000000*halfRead j.s = t ∧ t ≤ c+j.s.next.high ∧
      t+3*halfRead j.s ≤ z ∧ z ≤ t+603*halfRead j.s ∧
      captures j.r j.h o c ∧ linkedDates j.r j.h o c E := by
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have fee := Stage.passage_room j.s (Assembly.receiver.room g)
  have gap : e.a+j.s.next.high < e.v := e.late
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  obtain ⟨a,az⟩ := exists_add_of_le (show 603*halfRead j.s ≤ z by
    rify at old size pos ⊢;linarith only [old,size,pos,NNReal.coe_nonneg b])
  rw [add_comm _ a] at az
  have old' : b+12000000000*halfRead j.s < a := by
    rify at old az size pos ⊢;linarith only [old,az,size,pos]
  obtain ⟨l,t,left,mid,live⟩ : ∃ l t, a ≤ t ∧ t ≤ a+600*(j.s.Q:Time)*j.s.high ∧
      belonging j.A o l t := by
    by_contra! no
    obtain ⟨k,n,low,high,owned⟩ := firstFrom (g:=g) (j:=j) mem
      ((le_self_add.trans az.ge).trans (le_self_add.trans endAt)) (.inr no)
    exact (not_lt_of_ge (low.trans (owner.2.2 k n high owned))) (le_self_add.trans_lt old')
  rw [mul_assoc] at mid
  change t ≤ a+600*halfRead j.s at mid
  have slot : t+3*halfRead j.s ≤ z := by
    rify at mid az ⊢;linarith only [mid,az]
  have last : t ≤ T := (le_self_add.trans slot).trans (le_self_add.trans endAt)
  have aged := old'.trans_le left
  have own : LastOwner (g:=g) j o X b t := ⟨owner.1,le_self_add.trans aged.le,
    fun n v q => owner.2.2 n v (q.trans last)⟩
  let d := z+100000000000000000000*halfRead j.s-j.s.next.high
  have floor : z+100000000000000000000*halfRead j.s ≤ d+j.s.next.high :=
    tsub_le_iff_right.mp le_rfl
  have cd : d = 0 ∨ d+j.s.next.high=z+100000000000000000000*halfRead j.s := by
    rcases le_total (z+100000000000000000000*halfRead j.s) j.s.next.high with h|h
    · exact .inl (tsub_eq_zero_of_le h)
    · exact .inr (tsub_add_cancel_of_le h)
  have modern : d+10*j.s.high+12000000000*halfRead j.s ≤ t := by
    rcases cd with h|h
    · rify at h az gap debt size pos left ⊢;linarith only [h,az,gap,debt,size,pos,left,NNReal.coe_nonneg e.a]
    · rify at h az fee size pos left ⊢;linarith only [h,az,fee,size,pos,left]
  have guard : j.protectedBand o e.a d e.v := by
    apply j.flank_watch e.wideAt near
    · rify at floor debt gap size pos fee ⊢; linarith only [floor,debt,gap,size,pos,fee]
    · rify at right size pos fee ⊢; linarith only [right,size,pos,fee]
  have mark : j.strike o d e.v p₀ z := by
    refine ⟨loc,?_,(le_self_add.trans endAt).trans (prior.le.trans le_self_add),fault⟩
    rify at slot modern size pos ⊢;linarith only [slot,modern,size,pos]
  have dry : j.clearBand o d t := by
    intro w hw v lo hi h
    have mark' : j.strike o d e.v w v := ⟨hw,lo,hi.trans (add_le_add_left (last.trans prior.le) _),h⟩
    have clash := (j.near_hit guard mark mark').2.2
    rify at clash hi slot size pos ⊢; linarith only [clash,hi,slot,size,pos]
  have seen : SurveyAt (g:=g) j o b d t := by
    refine ⟨aged,?_⟩
    intro w start earlier cost
    obtain ⟨h,range,cand,_⟩ := Home.slot init dry live own start earlier cost
    exact ⟨h,range,cand⟩
  obtain ⟨E,ex⟩ := exists_add_of_le (show 11000000000*halfRead j.s ≤ t by
    rify at aged size pos ⊢;linarith only [aged,size,pos,NNReal.coe_nonneg b])
  rw [add_comm _ E] at ex
  have room : z ≤ t+603*halfRead j.s := az.le.trans (add_le_add_left left _)
  suffices ∃ c, d+3*j.s.high ≤ c ∧ c < E ∧ t ≤ c+j.s.next.high ∧ captures j.r j.h o c ∧ linkedDates j.r j.h o c E by
    obtain ⟨c,ld,ce,tc,stamp,link⟩ := this
    exact ⟨d,c,E,t,dry,ld,ce,ex.symm,tc,slot,room,stamp,link⟩
  by_cases long : d+j.s.next.high ≤ t+10000000000000000000000*halfRead j.s
  · exact dataStamp init dry own modern long seen ex.symm
  have zero : d = 0 := cd.resolve_right (by
    intro full
    apply long
    rify at full room size pos ⊢;linarith only [full,room,size,pos])
  have early : t ≤ b+j.s.next.high := by
    have h := lt_of_not_ge long
    rify at zero h size pos ⊢;linarith only [zero,h,size,pos,NNReal.coe_nonneg b]
  have deep : deepPast j.s j.L j.h X b := by
    obtain ⟨k,on,atP⟩ := Cradle.Splice.spot own.1.1
    intro v dist r hi _
    rw [atP] at dist
    have covered := Ten.in_I.mp (protected_pitch on
      (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) dist)
    simp only [Bool.false_eq_true,ite_false] at covered
    exact dry v (by unfold Stage.reach;omega) r
      (by rw [zero];positivity) (hi.trans (add_le_add_left own.2.1 _))
  have birth := ownerLag (y:=o) init deep own.1.1.2 (fun _ _ => own.1.1)
  rw [mul_assoc] at birth
  change 1200*halfRead j.s < b at birth
  have offset : d+60000000*j.s.high ≤ b := by
    rify at zero birth size pos ⊢;linarith only [zero,birth,size,pos]
  exact freshStamp init dry own modern ⟨offset,early⟩ seen ex.symm
end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
