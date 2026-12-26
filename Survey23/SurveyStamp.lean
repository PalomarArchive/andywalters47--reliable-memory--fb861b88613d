module

public import Survey23.StampYoung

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
/-- Precisely the part of Survey used once the permission is in hand. -/
def SurveyAt (j : MachineStage g) (o : ℤ) (b d T : Time) : Prop :=
  b+12000000000*halfRead j.s < T ∧
  ∀ r, d+10*j.s.high+1202*halfRead j.s ≤ r → b+1202*halfRead j.s ≤ r →
    r+11000000000*halfRead j.s ≤ T →
    ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h

theorem finishLink (report : SurveyAt (g:=g) j o b d T)
    (endAt : E+11000000000*halfRead j.s = T)
    (initial : captures j.r j.h o c)
    (cost : ∀ v, c ≤ v → v ≤ E → v ≤ d+10*j.s.high+1203*halfRead j.s ∨
      v ≤ b+1203*halfRead j.s → linkedDates j.r j.h o c v) :
    linkedDates j.r j.h o c E := by
  intro v date
  have lt : (Nineteen.lookback j.s:Time) = 2*halfRead j.s := by
    unfold Nineteen.lookback halfRead Level.high
    push_cast
    ring
  by_cases first : v < c+2*halfRead j.s
  · exact ⟨c,le_rfl,date.1,lt ▸ first,initial.1⟩
  by_cases early : v ≤ d+10*j.s.high+1203*halfRead j.s ∨ v ≤ b+1203*halfRead j.s
  · exact cost v date.1 date.2 early v ⟨date.1,le_rfl⟩
  push Not at early
  obtain ⟨r,er⟩ := exists_add_of_le (le_add_self.trans (le_of_not_gt first) |>.trans' (by
    exact le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2) : halfRead j.s ≤ 2*halfRead j.s))
  rw [add_comm] at er
  have size := Span.wide j
  have pos := Damage.positive j.s
  obtain ⟨h,⟨rh,late⟩,hit⟩ := report.2 r (by
      have one := early.1
      rify at er one ⊢; linarith only [er,one]) (by
      have two := early.2
      rify at er two ⊢;linarith only [er,two])
    ((add_le_add_left ((le_self_add.trans er.ge).trans date.2) _).trans endAt.le)
  refine ⟨h,?_,?_,?_,hit⟩
  · have ahead := le_of_not_gt first
    rify at rh er ahead size pos ⊢;linarith only [rh,er,ahead,size,pos]
  · rify at er late size pos ⊢;linarith only [er,late,size,pos]
  rw [lt]
  rify at er rh pos size ⊢;linarith only [er,rh,pos,size]

/-- Find a linked capture from a structural survey. No assumption of a
ballot, the decoded value at the parent, or a full row at the emitting date. -/
theorem dataStamp (init : j.startBirth) (dry : j.clearBand o d T)
    (owner : LastOwner (g:=g) j o x b T)
    (modern : d+10*j.s.high+12000000000*halfRead j.s ≤ T)
    (long : d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s)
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
  by_cases fresh : d+60000000*j.s.high ≤ b ∧ T ≤ b+j.s.next.high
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
  let W := max (max b (d+10*j.s.high)+1202*halfRead j.s) (T-j.s.next.high)
  have bw : b+1202*halfRead j.s ≤ W :=
    (add_le_add_left (le_max_left _ _) _).trans (le_max_left _ _)
  have dw : d+10*j.s.high+1202*halfRead j.s ≤ W :=
    (add_le_add_left (le_max_right _ _) _).trans (le_max_left _ _)
  have room : W+j.s.next.high ≤ t+1000000000000000000000000000000*halfRead j.s := by
    unfold W
    rw [←max_add_add_right,←max_add_add_right,←max_add_add_right]
    refine max_le (max_le ?_ ?_) ?_
    · by_cases late : d+60000000*j.s.high ≤ b
      · have h := lt_of_not_ge (fun h => fresh ⟨late,h⟩)
        rify at h size pos rt endAt er ⊢; linarith only [h,size,pos,rt,endAt,er]
      have h := lt_of_not_ge late
      rify at long h size pos rt endAt er ⊢;linarith only [long,h,size,pos,rt,endAt,er]
    · rify at long size pos rt endAt er ⊢;linarith only [long,size,pos,rt,endAt,er]
    rcases le_total T j.s.next.high with h|h
    · rw [tsub_eq_zero_of_le h,zero_add]
      rify at long size pos rt endAt er ⊢
      linarith only [long,size,pos,rt,endAt,er,NNReal.coe_nonneg d]
    rw [tsub_add_cancel_of_le h]
    rify at size pos rt endAt er ⊢;linarith only [size,pos,rt,endAt,er]
  have area : j.clearBand o d t := fun z rz v l h => dry z rz v l (h.trans (add_le_add_left tt _))
  have band : Thrust.Strip j o d W t := by
    refine ⟨init,area,le_self_add.trans dw,?_,cand.2.2⟩
    intro v interval y base role
    exact Blackout.noLate cand.2.2 own area (by omega) (bw.trans interval.1)
      (dw.trans interval.1) interval.2 interval.2 base role
  obtain ⟨c,wc,ct,stamp⟩ := band.capture room
  have low : d+3*j.s.high ≤ c := by
    apply le_trans _ wc.le
    rify at dw pos size ⊢;linarith only [dw,pos,size]
  refine ⟨c,low,ct.trans_le te',tsub_le_iff_right.mp ((le_max_right _ _).trans wc.le),
    stamp,finishLink report endAt stamp ?_⟩
  intro v cv _ early y hy
  refine ⟨c,le_rfl,hy.1,?_,stamp.1⟩
  have lt : (Nineteen.lookback j.s:Time) = 2*halfRead j.s := by
    unfold Nineteen.lookback halfRead Level.high
    push_cast
    ring
  rw [lt]
  have uv := hy.2
  rcases early with h|h
  · rify at h dw wc uv size pos ⊢;linarith only [h,dw,wc,uv,size,pos]
  rify at h bw wc uv size pos ⊢;linarith only [h,bw,wc,uv,size,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
