module

public import Cone22.Prefix
public import Cone22.Rollback

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cone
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
structure BallotAt (j : MachineStage g) (o : ℤ) (b c t a w : Time) (dye : Bool)
    (scar : Fin 2 → ℕ) : Prop where
  start : c+10*j.s.high ≤ a
  ready : a+267*j.s.high < w
  low : w ≤ a+500*halfRead j.s
  quote : b < a+585*halfRead j.s
  stop : w ≤ t
  voted : Splice.Voted j o a w dye
  seen : ∀ i < j.s.Q, Splice.Watched j (Splice.pitch j o i) o a w
  ink : Duet.Letters (g:=g) j o w (inkAt j o w) scar

namespace Route
variable (route : Route j e c X z x b)
include route

theorem deadline : e.v ≤ z+25*halfRead j.s := by
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ halfRead j.s := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have endAt := route.horizon
  rify at wide endAt ⊢;linarith only [wide,endAt]

theorem ballot (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) (on : i < j.s.Q) (scar : Fin 2 → ℕ) :
    ∃ a w dye, BallotAt j e.x b c e.v a w dye scar := by
  obtain ⟨k,site,u,r,bu,near,ru,soon,read⟩ := route.origin mid safe on
  have stopR := ru.le.trans near.date
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have gap := route.gap
  have horizon := route.deadline
  obtain ⟨a,quote⟩ := exists_add_of_le (show 584*halfRead j.s ≤ r by
    rify at pos size gap bu soon ⊢;linarith only [pos,size,gap,bu,soon,NNReal.coe_nonneg c])
  rw [add_comm] at quote
  let w := a+halfRead j.s
  let p := a+534*halfRead j.s
  have date : p+50*halfRead j.s = r := by unfold p;rw [quote];ring
  have fee : w+oldLag j.s j.s.Q = p := by unfold p w oldLag halfRead;ring
  have start : c+10*j.s.high ≤ a := by
    rify at pos size gap bu soon quote ⊢;linarith only [pos,size,gap,bu,soon,quote]
  have time : b < a+585*halfRead j.s := by
    rify at pos size bu soon quote ⊢;linarith only [pos,size,bu,soon,quote]
  have wp : w ≤ p := le_self_add.trans fee.le
  have stop := (le_self_add.trans date.le).trans stopR
  have space : p+20*j.s.high ≤ z := by
    rify at pos size date horizon stopR ⊢;linarith only [pos,size,date,horizon,stopR]
  have pad : c+12*j.s.high ≤ p := by
    unfold p
    rify at pos size start ⊢;linarith only [pos,size,start]
  have stock := route.rollback mid safe site near ru read pad date
  have long := route.remote site (le_self_add.trans pad) stop space stock
  have paid : c+900000000*halfRead j.s ≤ a := by
    unfold p at long
    rify at pos size long ⊢;linarith only [pos,size,long]
  have window := route.preWindow (paid.trans (show a ≤ p from le_self_add)) stop space
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at size pos ⊢;linarith only [size,pos]
  have span : p ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bank := route.prePaid start stop space span
  have voted := Duet.paidDated j (Sprout.funds j) bank stock.home stock.old warm fee
  have prior : Recent.Earlier j e.x (c+900000000*halfRead j.s) p a w
      (atCell j.A ⟨pitch j e.x k,p⟩).color := ⟨window,paid,warm,voted,paidWatch bank wp voted,wp⟩
  refine ⟨a,w,_,start,warm,?_,time,wp.trans stop,voted,prior.seen,prior.ink⟩
  exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 500)) _

end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Cone
