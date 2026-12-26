module

public import Spring22.Fallback

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Spring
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
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain

/-- Last-stock admission uses the observed cohort, actual coverage and
no exceptional physical exit at q + 1. There is no age precondition. -/
theorem stockAdmission (init : j.startBirth)
    (area : Coverage (g:=g) j o (z+50*j.s.high) t)
    (row : Nineteen.cohort j.r j.h o t) (stock : Pick j o b z t q n)
    (long : b+1210*halfRead j.s ≤ t) (no : ¬ExitIn j o (q+1)) :
    ∃ s, EdgeRead j o b z t s q n := by
  have head := (add_le_add_left (le_max_right _ _) _).trans stock.after
  have cost : 100002*j.s.high ≤ q :=
    (mul_le_mul_of_nonneg_right (by norm_num : (100002:Time) ≤ 250000) zero_le).trans
      (le_add_self.trans head)
  obtain ⟨s,date⟩ := exists_add_of_le cost
  rw [add_comm] at date
  have pos := Damage.positive j.s
  have lo : z+50*j.s.high ≤ s := by
    rify at pos head date ⊢
    linarith only [pos,head,date]
  have floor : 2*j.s.high ≤ s :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans lo)
  have first : 4*j.s.high ≤ q+1 :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 100002) zero_le).trans
      (cost.trans le_self_add)
  have sq : s ≤ q+1 := (le_self_add.trans date.ge).trans le_self_add
  have limit : q+1+3014000000000*j.s.high ≤ b+1210*halfRead j.s := by
    have endAt := stock.before
    have wide := Blank.room j
    have high := Shoulder.unit j
    rify at pos endAt wide high ⊢
    linarith only [pos,endAt,wide,high]
  exact ⟨s,stock,init,area.later lo,floor,date.symm,limit,
    area.later (lo.trans sq),row,first,stock.stop,limit.trans long,
    fun _ when _ here => paid_if_no_exit no when here⟩

theorem fullDuration (j : MachineStage g) :
    10000000000000000*halfRead j.s ≤ Blank.cycleCost j := by
  have high := Pace.capacity j
  have compute := Wake.computeScale j.s
  have room := Glass.half j.s
  have fit : 10000000000000000*j.s.Q ≤ j.s.U := by omega
  unfold halfRead Blank.cycleCost
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fit) zero_le

theorem horizon (long : b+130*Blank.cycleCost j < t) :
    b+3000000000000*halfRead j.s < t ∧
      b+3000000000000*halfRead j.s ≤ b+j.s.next.high := by
  have fit := fullDuration j
  have next := Blank.duration j
  have nonneg := NNReal.coe_nonneg (halfRead j.s)
  rify at fit next long ⊢
  constructor <;> linarith only [fit,next,long,nonneg]

theorem sweepRoom (early : a ≤ b+1210*halfRead j.s) :
    a+3*j.s.high ≤ clockDate j.s a (sweepCost j.s+8) ∧
    clockDate j.s a (sweepCost j.s+8)+900000000001*j.s.high ≤ b+3000000000000*halfRead j.s := by
  have charge : clockDate j.s a (sweepCost j.s+8) ≤ a+2999999998789*halfRead j.s := by
    unfold clockDate halfRead
    rw [←mul_assoc 2999999998789]
    apply add_le_add_right
    have width := stockWidth j
    have small : sweepCost j.s+8 ≤ 2999999998789*j.s.Q := by unfold sweepCost splitSpan;omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) zero_le
  constructor
  · simpa only [clockDate,Nat.cast_ofNat] using clockDate_mono j.s a
      (show 3 ≤ sweepCost j.s+8 by omega)
  have size := Blank.room j
  have pos := Damage.positive j.s
  rify at charge early size pos ⊢;linarith only [charge,early,size,pos]

theorem Route.edge (route : Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high) (close : 16*z ≤ 16*b+halfRead j.s)
    (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) (site : i < j.s.Q)
    (F : EdgeRead j e.x b z e.v s q n)
    (first : q+1+6600000000*j.s.high ≤ a) (last : a ≤ q+1+3000000000000*j.s.high)
    (row : Nineteen.cohort j.r j.h e.x a) :
    ∃ k < j.s.Q, 4*Phase.phase j (pitch j e.x k) a+8000000000048 ≤ j.s.Q := by
  rcases F.stock.mark with eq|old
  · have age := route.fallback near close mid safe site F eq first last (Sprout.stamped row site)
    have low : Phase.phase j (pitch j e.x i) a ≤ posAge j (pitch j e.x i) a := min_le_left _ _
    exact ⟨i,site,by omega⟩
  obtain ⟨k,on,low⟩ := F.low old first last
  have width := stockWidth j
  exact ⟨k,on,by omega⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Spring
