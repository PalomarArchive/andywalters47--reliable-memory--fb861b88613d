module

public import Passage22.Seed

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

theorem oldEnough (j : MachineStage g) (date : a+1000000000000*halfRead j.s = s)
    (stop : v ≤ s+2*length j.s) (big : 1000000000000000000000000000000*j.s.Q ≤ n) :
    priorPhase j.s a v n := by
  have min : ((1000000000000000000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ (n:Time)*(j.s.low/4) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr big) zero_le
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  have total := mul_le_mul_of_nonneg_left ratio (zero_le : 0 ≤ (j.s.Q:Time))
  have high : j.s.low ≤ j.s.high := (limits j.s).2.2.2.1
  have size := Span.wide j
  have pos := Damage.positive j.s
  unfold length at stop
  unfold halfRead at stop size date
  unfold priorPhase
  push_cast at min
  rify at min total high size pos stop date ⊢
  linarith only [min,total,high,size,pos,stop,date]

theorem impossible (j : MachineStage g) (o : ℤ)
    (late : s+length j.s ≤ v) (res : resident j.r j.h o ⟨x,v⟩)
    (limit : Twenty.age j.r j.h ⟨x,v⟩ k ≤ j.s.U+10000000000*j.s.Q)
    (time : j.liftPrice (pay j o s v) ⟨x,v⟩ k 0) : False := by
  have radius := j.inside_radius res
  have age : 134*Twenty.age j.r j.h ⟨x,v⟩ k+67*Twenty.radius j.r j.h ⟨x,v⟩ ≤
      134*j.s.U+1340000000134*j.s.Q := by omega
  have bound := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr age)
    (zero_le : (0:Time) ≤ j.s.high)
  have cost := rent_bound j o s v
  have wide := positive j
  unfold liftPrice pay at time
  rw [cutCalls_zero] at time
  dsimp only at time
  unfold length at late
  unfold halfRead at late time cost wide
  push_cast at time bound
  rify at time bound late cost wide
  linarith only [time,bound,late,cost,wide]

theorem Entry.peak (f : Entry j o d w t s)
    (late : s+length j.s ≤ v) (stop : v ≤ s+2*length j.s)
    (full : cohort j.r j.h o v) : hot j o v := by
  obtain ⟨a,date⟩ := exists_add_of_le (le_add_self.trans f.first)
  rw [add_comm] at date
  have base := f.initial date.symm
  have lo : start j.s s ≤ v :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (100000:Time) ≤
      10000000000000000000) zero_le) _) late
  intro i site
  by_contra! low
  let x := pitch j o i
  have res : resident j.r j.h o ⟨x,v⟩ := j.cohort_resident full site
  have mem : (headAt j.r j.h ⟨x,v⟩).kind = .member := (full.2 i site).2
  change min (headAt j.r j.h ⟨x,v⟩).age.val
    (j.s.U-(headAt j.r j.h ⟨x,v⟩).age.val) < 10000000000*j.s.Q at low
  have size := large j
  obtain ⟨k,upper,lower⟩ : ∃ k, Twenty.age j.r j.h ⟨x,v⟩ k ≤ j.s.U+10000000000*j.s.Q ∧
      1000000000000000000000000000000*j.s.Q ≤ Twenty.age j.r j.h ⟨x,v⟩ k := by
    rcases min_lt_iff.mp low with after|before
    · refine ⟨1,?_⟩
      change (headAt j.r j.h ⟨x,v⟩).age.val+1*j.s.U ≤ _ ∧ _ ≤ (headAt j.r j.h ⟨x,v⟩).age.val+1*j.s.U
      omega
    have range : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U := Fin.isLt _
    refine ⟨0,?_⟩
    simp only [Twenty.age,zero_mul,add_zero]
    omega
  have now : j.liftOK o a ⟨x,v⟩ k := ⟨res,.inr mem,oldEnough j date.symm stop lower⟩
  exact impossible j o late res upper (f.toCoast.balance (le_self_add.trans date.ge) base lo stop now)

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
