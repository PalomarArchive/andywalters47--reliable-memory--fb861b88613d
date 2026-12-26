module

public import Spent21.Coverage
public import Gacs.Paper.Frontier.DuetChainConnected

/-! Move the last stock pitch to a nearby held wing. Earlier reads in
the charged path need coverage only from the voting date onwards. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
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

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


open Spine.Passage.Chain

namespace ReturnRow
variable (seed : ReturnRow j o p b t a w dye)
include seed

theorem emptyWing (stock : LastStock (g:=g) j o b t q n)
    (gap : AfterGap (g:=g) j o x b) (endAt : q ≤ t)
    (stamp : u+100000*j.s.high = q)
    (near : |y-pitch j o n| ≤ 107*(j.s.B:ℤ))
    (range : z ∈ Set.Icc u (u+4*j.s.high)) : ¬belonging j.A o y z := by
  have date := seed.date
  have floor := seed.floor.trans (le_self_add.trans seed.past.le)
  have pq : p ≤ q := seed.start.trans (le_self_add.trans
    (seed.past.le.trans (le_self_add.trans (seed.date.le.trans stock.after))))
  intro hit
  obtain ⟨openAt,span,_,wide⟩ := stockDates stock date
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  obtain ⟨left,right⟩ := range
  rcases stock.mark with eq|⟨home,mark⟩
  · apply gap.2 y z _ _ hit
    · rify at stamp eq right pos ⊢;linarith only [stamp,eq,right,pos]
    rw [←eq,←stamp]
    exact add_le_add left wide
  have survey : Survey j o w q := fun k on => ⟨seed.window.clear q endAt (pq.trans le_self_add) k on,floor,span⟩
  have ready : w+j.s.high < z := by
    rify at openAt left stamp pos ⊢
    linarith only [openAt,left,stamp,pos]
  have early : z+57031*j.s.high ≤ q := by
    rify at right stamp pos ⊢
    linarith only [right,stamp,pos]
  exact wideRange j (Sprout.funds j) survey home mark ready early hit near


theorem moved (birth : j.startBirth) (gap : AfterGap (g:=g) j o x b)
    (stock : LastStock (g:=g) j o b t q n) (first : q ≤ v)
    (endAt : v ≤ q+9000000000*j.s.high) (last : v ≤ t)
    (on : i < j.s.Q) (close : |(i:ℤ)-n| ≤ 64)
    (mem : belonging j.A o (pitch j o i) v) : posAge j (pitch j o i) v ≤ 1000000000000 := by
  have date := seed.date
  have floor := seed.floor
  have start := seed.ready
  obtain ⟨stamp,_,bill,_⟩ := stockDates stock date
  have warm : 2*j.s.high ≤ w := floor.trans (le_self_add.trans start.le)
  have ok : 100000*j.s.high ≤ q := (mul_le_mul_of_nonneg_right
    (by norm_num : (100000:Time) ≤ 100002) zero_le).trans (le_add_self.trans stamp)
  obtain ⟨u,sum⟩ := exists_add_of_le ok
  rw [add_comm] at sum
  have wu : w ≤ u := le_of_add_le_add_right
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (100000:Time) ≤ 100002) zero_le) _).trans (stamp.trans sum.le))
  have elapsed : v ≤ u+10000000000*j.s.high := by
    apply endAt.trans
    rw [sum,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have read : StockRead (g:=g) j o u v := by
    refine ⟨birth,seed.coverage wu last,warm.trans wu,elapsed,?_,?_⟩
    · apply elapsed.trans
      rw [reachSpan]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show 10000000000 ≤ 10000000*j.s.Q by have := stockWidth j; omega)) zero_le) _
    intro y z range member
    obtain ⟨k,site,rfl⟩ := Cradle.Splice.spot member
    exact (seed.young (wu.trans range.1) (range.2.trans last)
      ((range.2.trans endAt).trans_lt bill) site member).trans_le (by have := Cradle.Glass.half j.s;omega)
  refine ageTrace read mem on (le_self_add.trans (sum.ge.trans first)) ?_
  intro y near z range
  apply seed.emptyWing stock gap (first.trans last) sum.symm _ range
  have bound : |pitch j o i-pitch j o n| ≤ 64*(j.s.B:ℤ) := by
    rw [show pitch j o i-pitch j o n = ((i:ℤ)-n)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right close (by positivity)
  refine (abs_sub_le _ (pitch j o i) _).trans ((add_le_add near bound).trans ?_)
  rw [←add_mul]
  norm_num

theorem sideAge (start : j.startBirth) (gap : AfterGap (g:=g) j o x b)
    (stock : LastStock (g:=g) j o b t q n) (W : Extended (g:=g) j o (q+1) t)
    (early : q+1+6600000000*j.s.high ≤ v)
    (late : v ≤ q+1+3000000000000*j.s.high) :
    ∃ k < j.s.Q, 4*posAge j (pitch j o k) v + 8000000000048 ≤ j.s.Q := by
  obtain ⟨i,on,close,D,way⟩ := wingAt j o stock.site
  let z := q+1+6600000000*j.s.high
  let y := pitch j o i
  have first : q+1 ≤ z := le_self_add
  have last := late.trans W.horizon
  have same (l) (e : l ∈ Set.Icc z v) : belonging j.A o y l :=
    (W.side ⟨e.1,e.2.trans late⟩ way).1
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have ready : z ≤ q+9000000000*j.s.high := by
    unfold z
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have age := seed.moved start gap stock (le_self_add.trans first)
    ready (early.trans last) on close (same z ⟨le_rfl,early⟩)
  have limit : v ≤ q+1+3014000000000*j.s.high := late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have lane := W.throughout on first early limit
  have run := lane.run le_rfl early le_rfl (fun s h => (same s h).2)
  have drift := j.body_drift run (n:=3000000000000) (by
    rw [Nat.cast_ofNat]
    exact late.trans (add_le_add_left first _))
    (fun s h => W.young s ⟨first.trans h.1,h.2.trans limit⟩ _ (same s h))
  change posAge j (pitch j o i) v ≤ posAge j (pitch j o i) z + 2*3000000000000+2 at drift
  refine ⟨i,on,?_⟩
  have width := stockWidth j
  omega

end ReturnRow

end
end Gacs.Paper.Frontier.Cradle.Glass
