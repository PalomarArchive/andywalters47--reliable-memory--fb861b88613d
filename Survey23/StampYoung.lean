module

public import Survey23.StampReset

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
variable {T : Time}
theorem youngHome (init : j.startBirth) (dry : j.clearBand o d T)
    (owner : LastOwner (g:=g) j o x b t)
    (after : d+2000000*j.s.high ≤ b) (budget : b+1203*halfRead j.s ≤ t)
    (enough : t ≤ T) (row : cohort j.r j.h o t) :
    ∃ c, b ≤ c ∧ c < t ∧ captures j.r j.h o c ∧
      (∀ v, c ≤ v → v ≤ b+1203*halfRead j.s → cohort j.r j.h o v) := by
  have pos := Damage.positive j.s
  have size := Span.wide j
  have f : j.clearBand o (d+40*j.s.high) t :=
    fun z rz v lo hi => dry z rz v (le_self_add.trans_lt lo) (hi.trans (add_le_add_left enough _))
  obtain ⟨s,eq⟩ := exists_add_of_le (show 200000*j.s.high ≤ b by
    rify at pos after ⊢;linarith only [pos,after,NNReal.coe_nonneg d])
  rw [add_comm] at eq
  have seed := stampClock f owner after eq.symm
  obtain ⟨q,n,stock⟩ := seed.lastStock owner row seed.late
  have endAt := stockEnd stock
  rw [mul_assoc 534] at endAt
  change q+1+3000000000000*j.s.high ≤ b+534*halfRead j.s at endAt
  have long : q+1+3014000000000*j.s.high ≤ t := by
    rify at size pos endAt budget ⊢
    linarith only [size,pos,endAt,budget]
  have book : ∀ h, b+6600000000*j.s.high ≤ h → h ≤ t → Nineteen.reserve j.s j.L j.h o h := by
    intro h early ht
    exact Recall.reserve dry (by rify at pos after early ⊢;linarith only [pos,after,early]) (ht.trans enough)
  obtain ⟨k,bk,limit,_,candidate,full⟩ :=
    seed.earlyCandidate init owner row stock long book
  have big := Stage.passage_room j.s (Assembly.receiver.room g)
  have edge := limit.trans endAt
  have fit : k ≤ b+j.s.next.high := by
    rify at size pos edge big ⊢;linarith only [size,pos,edge,big]
  obtain ⟨c,bc,ck,stamp⟩ := relativeCapture owner bk fit candidate full
  have stop : c < b+1203*halfRead j.s := by
    rify at size pos edge ck ⊢;linarith only [size,pos,edge,ck]
  refine ⟨c,bc,stop.trans_le budget,stamp,?_⟩
  obtain ⟨a,age⟩ := exists_add_of_le (show 3*j.s.high ≤ c by
    rify at pos after bc ⊢;linarith only [pos,after,bc,NNReal.coe_nonneg d])
  rw [add_comm] at age
  have room : d+10*j.s.high ≤ a := by
    rify at pos after bc age ⊢;linarith only [pos,after,bc,age]
  have lead : ∀ v ∈ Set.Icc a (a+3*j.s.high), cohort j.r j.h o v := by
    intro v span
    refine (stamp.patient v (span.2.trans age.ge) ?_).1.cohort
    have costs := settle_full j.s (by have := stockWidth j;omega)
    rw [costs]
    have lo := span.1
    rify at pos age lo ⊢
    linarith only [pos,age,lo]
  have off : ¬Phase.HoldTest.departure j o a (b+1203*halfRead j.s) := by
    rintro ⟨v,low,high,_,i,on,u,early,_,read,here,_,ending,_⟩
    have uv := read.before
    have su : s ≤ u := by
      rify at pos eq bc age early ⊢; linarith only [pos,eq,bc,age,early]
    have paid : u < s+(j.s.compute:Time)*j.s.low := by
      have fee := Reach.computeFee j
      rify at pos eq size uv high fee ⊢; linarith only [pos,eq,size,uv,high,fee]
    have cold := seed.young su (uv.le.trans (high.trans budget)) paid on here
    have terminal : (atCell j.A ⟨pitch j o i,u⟩).age.val = j.s.U-1 := ending.1
    have pre := half j.s
    change (atCell j.A ⟨pitch j o i,u⟩).age.val < j.s.compute at cold
    omega
  intro v cv late
  exact Phase.HoldTest.hold (Break.pitch_guard dry room (budget.trans enough)) lead off v
    ⟨le_self_add.trans (age.ge.trans cv),late⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
