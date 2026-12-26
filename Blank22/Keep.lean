module

public import Blank22.Ballot

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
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
open Cone

namespace Later
variable (route : Later j e c X z x b)
include route

theorem before (done : v ≤ e.v) (fee : v+20*j.s.high ≤ z) :
    Coverage (g:=g) j e.x b v := by
  obtain ⟨l,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ c from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans route.earlyFloor.le)
  rw [add_comm] at eq
  have dry := (route.cluster.pre done fee).dry eq.symm le_rfl
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have gap := route.gap
  apply (checked_from dry).later
  rify at pos size gap eq ⊢;linarith only [pos,size,gap,eq]

theorem threshold (col : Seventeen.Locus.Column j.A y a e.v)
    (see : ∀ q ∈ Set.Icc a e.v, viewed j.A y q)
    (quote : b ≤ a+585*halfRead j.s) (later : a+3000*(j.s.Q:Time)*j.s.high ≤ v)
    (done : v ≤ e.v) (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = e.x)
    (old : Mature (atCell j.A ⟨y,v⟩) (15000000*j.s.Q)) : False := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  rw [mul_assoc] at later
  change a+3000*halfRead j.s ≤ v at later
  obtain ⟨u,step⟩ := exists_add_of_le (show 50*halfRead j.s ≤ v from
    (mul_le_mul_of_nonneg_right (by norm_num : (50:Time) ≤ 3000) zero_le).trans
      (le_add_self.trans later))
  rw [add_comm] at step
  have start : a+2*j.s.high ≤ u := by
    rify at pos size step later ⊢;linarith only [pos,size,step,later]
  have early : b+1200*(j.s.Q:Time)*j.s.high ≤ u := by
    rw [mul_assoc]
    change b+1200*halfRead j.s ≤ u
    rify at pos size step later quote ⊢;linarith only [pos,size,step,later,quote]
  have fee : u+20*j.s.high ≤ z := by
    have deadline := route.deadline
    rify at pos size step done deadline ⊢;linarith only [pos,size,step,done,deadline]
  have stock := oneBack col see start step.symm done ⟨base,old⟩
  have stop := (le_self_add.trans step.ge).trans done
  have terminal := Sprout.stamped (Route.now e) (show 0 < j.s.Q by have := stockWidth j;omega)
  exact noFurther (route.before stop fee) route.owner terminal y early stop stock.home stock.old

theorem edition (seed : BallotAt j e.x b c e.v a w dye scar)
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
  have late (y : ℤ) (near : Near j.s (pitch j e.x (Caller.offset j.s f k)) y 700)
      (q : Time) (later : a+2*j.s.high+3000*(j.s.Q:Time)*j.s.high ≤ q) (done : q ≤ e.v) :=
    let col := seed.columns inside safe _ near
    route.threshold col.1 col.2 quote later done
  refine ⟨left,right,(Route.now e),seed.aisle late inside safe,?_,late,
    fun l site => (seed.voted l site).2⟩
  rw [mul_assoc 500]
  exact seed.low.trans (add_le_add_left le_self_add _)

theorem letters (seed : BallotAt j e.x b c e.v a w dye scar)
    (shield : Recent.Shield j e.x c e.v scar) :
    Duet.Letters (g:=g) j e.x e.v (inkAt j e.x w) scar := by
  let A := Ribbon.receiver305 g
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have quote := seed.quote
  have past : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt seed.ready
  have start := seed.start.trans (le_self_add.trans past.le)
  have floor : 2*j.s.high ≤ w := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 10) zero_le).trans (le_add_self.trans start)
  have soon : e.v < w+(j.s.compute:Time)*j.s.low := by
    have clock := route.clock
    rify at pos size quote past clock ⊢;linarith only [pos,size,quote,past,clock]
  intro f away k i
  have ed := route.edition seed shield f k away
  have site : i < j.s.Q := Scalar.inside A.scale f k
  have watch : Watch (a:=A) j e.x i w e.v := by
    refine ⟨floor,soon,?_,?_⟩
    · obtain ⟨inside,safe⟩ := shield.2 f away k
      exact fun _ on _ prior cone => route.visible inside safe on (start.trans prior.le) cone
    intro l on
    have stock := ((seed.voted l on).1.1 w past le_rfl).1
    exact ⟨stock.live,stock.former⟩
  have young (q : Time) (start : w ≤ q) (last : q ≤ e.v)
      (mem : belonging j.A e.x (pitch j e.x i) q) : posAge j (pitch j e.x i) q < j.s.compute := by
    have paid := regrants A j watch i site q start (by simpa [arrives] using last) mem
    by_contra! violation
    exact (paid.trans_lt (last.trans_lt soon)).not_ge
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)
  have held := Impact.localHold ed (watch.seed i site) (fun _ ht _ q start read _ =>
    young q start (read.before.le.trans ht.2)) (Scalar.rail j.s f)
  exact held.trans (seed.ink f away k)

theorem keep : sealedRead (g:=g) j e := by
  intro scar fits
  have shield := route.collar fits
  by_cases any : ∃ i < j.s.Q, Stage.inside j.s i 1000000000000000 ∧
      j.cleanStrip e.x i 1000000000000000 c e.v
  · obtain ⟨i,on,mid,safe⟩ := any
    obtain ⟨a,w,dye,seed⟩ := route.ballot mid safe on scar
    have letters := route.letters seed shield
    have near : b ≤ a+1300*halfRead j.s :=
      seed.quote.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    exact from_vote route.owner seed.ready near seed.stop seed.seen letters
  exfalso
  apply noEmpty (g:=g) (j:=j) (o:=e.x) (t:=e.v) (scar:=scar)
  intro d f away k
  exact (any ⟨_,Scalar.inside (Ribbon.receiver305 g).scale f k,shield.2 f away k⟩).elim

end Later

end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
