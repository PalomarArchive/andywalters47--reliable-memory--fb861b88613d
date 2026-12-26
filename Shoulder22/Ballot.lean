module

public import Shoulder22.Prefix
public import Shoulder22.Scan

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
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
namespace Route
variable (route : Route j e c X z x b)
include route

/-- Recover the actual earlier row before projecting any masked letters. -/
theorem earlierFrom (near : b ≤ z+2000000*j.s.high)
    (supply : ∀ p, c+2*j.s.high ≤ p → p+50*halfRead j.s = b →
      ∃ n < j.s.Q, Stock j e.x (pitch j e.x n) p (768*j.s.Q)) :
    ∃ p₀ p a w dye, a+584*halfRead j.s = b ∧ w = a+halfRead j.s ∧
      c+10*j.s.high ≤ a ∧ b < a+585*halfRead j.s ∧ w ≤ e.v ∧
      Recent.Earlier j e.x p₀ p a w dye := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have gap := route.gap
  obtain ⟨a,quote⟩ := exists_add_of_le (show 584*halfRead j.s ≤ b by
    rify at pos size gap ⊢;linarith only [pos,size,gap,NNReal.coe_nonneg c])
  rw [add_comm] at quote
  let w := a+halfRead j.s
  let p := a+534*halfRead j.s
  have date : p+50*halfRead j.s = b := by unfold p;rw [quote];ring
  have fee : w+oldLag j.s j.s.Q = p := by unfold p w oldLag halfRead;ring
  have start : c+10*j.s.high ≤ a := by
    rify at pos size gap quote ⊢;linarith only [pos,size,gap,quote]
  have time : b < a+585*halfRead j.s := by
    rify at pos size quote ⊢;linarith only [pos,size,quote]
  have wp : w ≤ p := le_self_add.trans fee.le
  have stop := (le_self_add.trans date.le).trans route.owner.2.1
  have space : p+20*j.s.high ≤ z := by
    rify at pos size date near ⊢;linarith only [pos,size,date,near]
  have pad : c+2*j.s.high ≤ p := by
    unfold p
    rify at pos size start ⊢;linarith only [pos,size,start]
  obtain ⟨k,site,stock⟩ := supply p pad date
  have existsWindow : ∃ p₀, p₀ ≤ a ∧ ReturnWindow j e.x p₀ p := by
    rcases route.last with last|⟨_,past⟩
    · have long := route.remote last site (le_self_add.trans pad) stop space stock
      have paid : c+900000000*halfRead j.s ≤ a := by
        unfold p at long
        rify at pos size long ⊢;linarith only [pos,size,long]
      exact ⟨_,paid,route.preWindow last (paid.trans (show a ≤ p from le_self_add)) stop space⟩
    have budget := Blank.reserveCost j
    have paid : c+101*Blank.cycleCost j ≤ a := by
      rify at past budget quote ⊢
      linarith only [past,budget,quote,NNReal.coe_nonneg (halfRead j.s)]
    have pre := route.cluster.pre stop space
    have dry : j.clearBand e.x c p := by
      intro y on q lo hi
      exact pre y on q (lo.trans_le (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 6) zero_le) _)) hi
    have endAt := Blank.bandCharge j c
    obtain ⟨p₀,small,broken⟩ := break_in_band dry (endAt.trans (paid.trans (show a ≤ p from le_self_add)))
    exact ⟨p₀,(small.trans endAt).trans paid,broken.window⟩
  obtain ⟨p₀,paid,window⟩ := existsWindow
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at size pos ⊢;linarith only [size,pos]
  have span : p ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bank := route.prePaid start stop space span
  have voted := Duet.paidDated j (Sprout.funds j) bank stock.home stock.old warm fee
  exact ⟨p₀,p,a,w,_,quote.symm,rfl,start,time,wp.trans stop,window,paid,warm,voted,paidWatch bank wp voted,wp⟩

theorem earlier (near : b ≤ z+2000000*j.s.high) (short : e.v ≤ b+1300*halfRead j.s) :
    ∃ p₀ p a w dye, a+584*halfRead j.s = b ∧ w = a+halfRead j.s ∧
      c+10*j.s.high ≤ a ∧ b < a+585*halfRead j.s ∧ w ≤ e.v ∧
      Recent.Earlier j e.x p₀ p a w dye := by
  exact route.earlierFrom near (fun _ pad date => route.outerStock pad date short)

theorem ballot (near : b ≤ z+2000000*j.s.high) (short : e.v ≤ b+1300*halfRead j.s)
    (scar : Fin 2 → ℕ) :
    ∃ a w dye, a+584*halfRead j.s = b ∧ w = a+halfRead j.s ∧
      Cone.BallotAt j e.x b c e.v a w dye scar := by
  obtain ⟨_,_,a,w,dye,quote,date,start,time,stop,prior⟩ := route.earlier near short
  refine ⟨a,w,dye,quote,date,start,prior.ready,?_,time,stop,prior.voted,prior.seen,prior.ink⟩
  rw [date]
  exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 500)) _

omit route in
theorem edition (short : e.v ≤ b+1300*halfRead j.s)
    (seed : Cone.BallotAt j e.x b c e.v a w dye scar)
    (shield : Recent.Shield j e.x c e.v scar)
    (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
    (away : Twenty.outside scar f.val) :
    Edition (g:=g) j e.x (Caller.offset j.s f k) (a+2*j.s.high) w e.v := by
  have mid := (shield.small.2 f away k).1
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k mid
  obtain ⟨inside,safe⟩ := shield.2 f away k
  have quote : b ≤ a+2*j.s.high+585*halfRead j.s :=
    seed.quote.le.trans (add_le_add_left le_self_add _)
  have late (y : ℤ) (_near : Near j.s (pitch j e.x (Caller.offset j.s f k)) y 700)
      (q : Time) (later : a+2*j.s.high+3000*(j.s.Q:Time)*j.s.high ≤ q) (done : q ≤ e.v)
      (_base : Twelve.colony y (atCell j.A ⟨y,q⟩).toHead = e.x) :
      ¬Mature (atCell j.A ⟨y,q⟩) (15000000*j.s.Q) := by
    have pos := Damage.positive j.s
    have size := Glass.Barrier.huge j
    rw [mul_assoc 3000] at later
    change a+2*j.s.high+3000*halfRead j.s ≤ q at later
    exfalso
    rify at pos size quote later done short
    linarith only [pos,size,quote,later,done,short]
  refine ⟨left,right,(Route.now e),seed.aisle late inside safe,?_,late,
    fun l site => (seed.voted l site).2⟩
  rw [mul_assoc 500]
  exact seed.low.trans (add_le_add_left le_self_add _)

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
