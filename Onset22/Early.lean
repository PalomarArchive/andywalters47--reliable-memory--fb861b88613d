module

public import Onset22.Strip
public import Onset22.Frost

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



/-- The first grid point only pays a 2200-pitch shift from the
actual protected read. The short strike bound is used here. -/
theorem early (route : Spring.Route j e c X z x b)
    (chosen : Pick j e.x b z e.v q n)
    (near : b ≤ z+2000000*j.s.high) (close : 16*z ≤ 16*b+halfRead j.s)
    (site : i < j.s.Q) (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (low : start j q ≤ a) (high : a ≤ start j q+1)
    (time : a+3000*j.s.high ≤ e.v) (first : q ≤ max b z+3000000000*j.s.high) :
    ¬fullHeat j e.x a := by
  obtain ⟨k,inward,left,right⟩ := Dusk.near j site
  intro hot
  obtain ⟨mem,heat⟩ := hot k inward
  obtain ⟨r,date⟩ := route.resetDate
  have pos := Damage.positive j.s
  have one := Shoulder.unit j
  have bound : max b z ≤ z+2000000*j.s.high := max_le near le_self_add
  have paid : 16*max b z ≤ 16*b+halfRead j.s := by
    rcases max_choice b z with h|h
    · rw [h];exact le_self_add
    rw [h];exact close
  have big := Span.wide j
  unfold start at high low
  have done : a+3000*j.s.high ≤ b+1300*halfRead j.s := by
    rify at high one pos paid big first ⊢
    linarith only [high,one,pos,paid,big,first]
  have short : a+3000*j.s.high ≤ z+100000000000000*j.s.high := by
    rify at pos first bound high one ⊢
    linarith only [pos,first,bound,high,one]
  have past : r ≤ a :=
    (le_self_add.trans date.le).trans ((le_max_left _ _).trans (le_self_add.trans
      (chosen.after.trans (le_self_add.trans (le_self_add.trans low)))))
  have cone : arrives j.s i k a (a+3000*j.s.high) := by
    have dist : (↑(i-k+(k-i):ℕ):Time) ≤ 2200 := by
      exact_mod_cast (show i-k+(k-i) ≤ 2200 by omega)
    have step := (limits j.s).2.2.2.1
    have price := mul_le_mul_of_nonneg_right dist (show (0:Time) ≤ j.s.low/4 from zero_le)
    unfold arrives
    rify at step price pos ⊢
    linarith only [step,price,pos]
  have charge := route.meter date time (Shoulder.beforeCompute j date done) short
    mid safe (bulk inward).site past cone mem
  change r+(posAge j (pitch j e.x k) a:Time)*j.s.low ≤ a at charge
  have side : Phase.phase j (pitch j e.x k) a ≤ posAge j (pitch j e.x k) a := min_le_left _ _
  have deep : j.s.Q ≤ 8*posAge j (pitch j e.x k) a := heat.trans (Nat.mul_le_mul_left _ side)
  have fee := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr deep) (show 0 ≤ j.s.high from zero_le)
  rw [Nat.cast_mul,Nat.cast_ofNat] at fee
  have drift := mul_le_mul_of_nonneg_left (limits j.s).2.2.2.2
    (show (0:Time) ≤ posAge j (pitch j e.x k) a from zero_le)
  unfold halfRead at paid big
  rify at paid big high first date charge fee drift pos one
  linarith only [paid,big,high,first,date,charge,fee,drift,pos,one]

theorem cold (route : Spring.Route j e c X z x b)
    (chosen : Pick j e.x b z e.v q n)
    (near : b ≤ z+2000000*j.s.high) (close : 16*z ≤ 16*b+halfRead j.s)
    (site : i < j.s.Q) (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (long : b+10000000000000000*halfRead j.s ≤ e.v) :
    ¬fullHeat j e.x ⌈start j q⌉₊ := by
  have low := Nat.le_ceil (start j q)
  have high : (⌈start j q⌉₊:Time) ≤ start j q+1 := (Nat.ceil_lt_add_one zero_le).le
  have time : (⌈start j q⌉₊:Time)+3000*j.s.high ≤ e.v := by
    have stock := chosen.before
    have one := Shoulder.unit j
    have pos := Damage.positive j.s
    have big := Span.wide j
    unfold start at high ⊢
    rify at stock long one pos big high ⊢
    linarith only [stock,long,one,pos,big,high]
  rcases le_or_gt q (max b z+3000000000*j.s.high) with first|late
  · exact early route chosen near close site mid safe low high time first
  obtain ⟨k,inside,h⟩ := Frost.late route chosen late low high (le_self_add.trans time)
  intro hot
  exact (h (hot k inside).1).not_ge (hot k inside).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
