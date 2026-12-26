module

public import Inlet23.Before

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Inlet
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

open Spine.Passage.Chain
variable {T : Time}

open Stage.Doom Spine Spine.Passage
variable {r : Soundings.Row j e}

/-- Expose the same launch and either payment before imposing any restriction
on prior ownership. In the second case Before retains the actual early window. -/
theorem choice (init : j.startBirth) (long : Deep.Long r) :
    ∃ a, r.z+10000000000000*halfRead j.s ≤ a ∧
      a ≤ r.z+40000000000000000000*halfRead j.s ∧ a ≤ r.T ∧
      Thrust.launchRow j r.o a ∧ Thrust.hot j r.o a ∧
      (∀ k < j.s.Q, (stateRow j.r j.h r.o a k).age.val ≤ 20000000000000000000000000000*j.s.Q) ∧
      a+1000000000000000000000000000000000000*halfRead j.s < r.T ∧ (Post r a ∨ Before r) := by
  obtain ⟨_,a,lo,hi,stop,entry,hot,young,tail⟩ := long
  exact ⟨a,lo,hi,stop,entry,hot,young,tail,choiceAt init r lo stop entry hot⟩

/-- Retain the upper date in both the maximum and fallback cases. -/
theorem boundedStock (seed : Recent.Clock j o b t s)
    (owner : LastOwner (g:=g) j o x b t) (row : cohort j.r j.h o t) :
    ∃ q n, q ≤ t ∧ LastStock (g:=g) j o b t q n := by
  obtain ⟨q,n,site,after,qt,mark,spent⟩ := stockDate (j:=j) (o:=o) owner.2.1
  refine ⟨q,n,qt,site,after,?_,mark,spent⟩
  rcases mark with eq|⟨base,old⟩
  · exact eq.le.trans le_self_add
  exact le_of_not_ge (fun late => seed.swept owner row seed.late late qt base old)

/-- The last stock is no later than the beginning of the spent interval.
This covers the cost of earlyCandidate without a bound on total owner age. -/
theorem beforePatient (init : j.startBirth)
    (owner : LastOwner (g:=g) j r.o x b r.T) (after : e.a+2000000*j.s.high ≤ b)
    (paid : Before r) :
    ∃ h ∈ Set.Icc b r.T, candidate j.r j.h r.o h ∧ patient j.r j.h r.o h := by
  obtain ⟨p,stop,_,row,dry,l,start,spent,owners⟩ := paid
  have bp := owners x b owner
  have done : p ≤ r.T := le_self_add.trans (stop.trans (le_self_add.trans r.offset))
  have last : LastOwner (g:=g) j r.o x b p :=
    ⟨owner.1,bp.trans (le_self_add.trans start),fun y u endAt => owner.2.2 y u (endAt.trans done)⟩
  have pos := Damage.positive j.s
  have one := Shoulder.unit j
  have f : j.clearBand r.o (e.a+40*j.s.high) p :=
    fun z rz v lo hi => dry z rz v (le_self_add.trans_lt lo) hi
  obtain ⟨s,eq⟩ := exists_add_of_le (show 200000*j.s.high ≤ b by
    rify at pos after ⊢;linarith only [pos,after,NNReal.coe_nonneg e.a])
  rw [add_comm] at eq
  have seed := Recent.stampClock f last after eq.symm
  obtain ⟨q,n,qp,stock⟩ := boundedStock seed last row
  have ql : q ≤ l := by
    rcases stock.mark with eq|⟨base,old⟩
    · exact eq.le.trans bp
    exact le_of_not_ge (fun late => spent q ⟨late,qp⟩ _ base old)
  have long : q+1+3014000000000*j.s.high ≤ p := by
    rify at ql one pos start ⊢;linarith only [ql,one,pos,start]
  have book : ∀ h, b+6600000000*j.s.high ≤ h → h ≤ p → Nineteen.reserve j.s j.L j.h r.o h := by
    intro h early ht
    exact Recall.reserve dry (by rify at pos after early ⊢;linarith only [pos,after,early]) ht
  obtain ⟨k,bk,limit,_,cand,full⟩ := seed.earlyCandidate init last row stock long book
  have kp : k ≤ p := by
    rify at limit pos long ⊢;linarith only [limit,pos,long]
  exact ⟨k,⟨bk,kp.trans done⟩,cand,full⟩

theorem capture (init : j.startBirth) (long : Deep.Long r) (none : ¬ Soundings.Prior r) :
    Soundings.recentRead r := by
  obtain ⟨a,_,_,stop,_,_,_,_,either⟩ := choice init long
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) r.mem
  have latest := r.owners X b owner
  have prior : r.z < b+13000000000*halfRead j.s :=
    lt_of_not_ge fun h => none ⟨X,b,owner,h⟩
  have gap : e.a+j.s.next.high < e.v := e.late
  have fee := r.cost
  have H := Span.wide j
  have pos := Damage.positive j.s
  have after : e.a+2000000*j.s.high ≤ b := by
    rify at H pos prior gap fee ⊢;linarith only [H,pos,prior,gap,fee]
  have room : r.T ≤ b+j.s.next.high := by
    have last := r.signal.1
    rify at H pos prior fee last ⊢;linarith only [H,pos,prior,fee,last]
  have pay : ∃ h ∈ Set.Icc b r.T, candidate j.r j.h r.o h ∧ patient j.r j.h r.o h := by
    rcases either with ⟨h,⟨left,right⟩,cand,full⟩ | old
    · refine ⟨h,⟨?_,right.trans stop⟩,cand,full⟩
      rify at left latest pos ⊢;linarith only [left,latest,pos]
    exact beforePatient init owner after old
  obtain ⟨h,⟨bh,ht⟩,cand,full⟩ := pay
  obtain ⟨c,bc,ch,stamp⟩ := relativeCapture owner bh (ht.trans room) cand full
  refine ⟨c,stamp,?_,ch.trans ht,?_⟩
  · rify at bc after pos ⊢;linarith only [bc,after,pos,NNReal.coe_nonneg e.a]
  rify at H pos bc prior ⊢;linarith only [H,pos,bc,prior]

end
end Gacs.Paper.Frontier.Cradle.Glass.Inlet
