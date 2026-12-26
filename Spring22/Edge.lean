module

public import Spring22.Pin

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
open Spine.Passage.Chain


open Phase
structure EdgeRead (j : MachineStage g) (o : ℤ) (b z t s q : Time) (n : ℕ) : Prop where
  stock : Shoulder.Pick j o b z t q n
  birth : j.startBirth
  area : Coverage (g:=g) j o s t
  floor : 2*j.s.high ≤ s
  start : s+100002*j.s.high=q
  limit : q+1+3014000000000*j.s.high ≤ b+1210*halfRead j.s
  window : PaidBand (g:=g) j o (q+1) t

namespace EdgeRead
variable (seed : EdgeRead j e.x b z e.v s q n)
    (stock : Stock j e.x (pitch j e.x n) q (15000000*j.s.Q))
include seed stock

theorem emptyWing (stamp : u+100000*j.s.high = q)
    (near : |y-pitch j e.x n| ≤ 107*(j.s.B:ℤ))
    (range : h ∈ Set.Icc u (u+4*j.s.high)) : ¬belonging j.A e.x y h := by
  intro hit
  have openAt := seed.start
  have pos := Damage.positive j.s
  have size := Blank.room j
  have span : q ≤ s+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at size openAt pos ⊢
    linarith only [size,openAt,pos]
  have endAt : q ≤ e.v := le_self_add.trans (le_self_add.trans seed.window.room)
  have survey := seed.area.paid le_rfl endAt seed.floor span
  obtain ⟨left,right⟩ := range
  have ready : s+j.s.high < h := by
    rify at openAt left stamp pos ⊢
    linarith only [openAt,left,stamp,pos]
  have early : h+57031*j.s.high ≤ q := by
    rify at right stamp pos ⊢
    linarith only [right,stamp,pos]
  exact Impact.oldExcludes j survey stock.home stock.old ready hit (.inr ⟨early,near⟩)

theorem moved (first : q ≤ v) (endAt : v ≤ q+9000000000*j.s.high) (last : v ≤ e.v)
    (on : i < j.s.Q) (close : |(i:ℤ)-n| ≤ 64)
    (mem : belonging j.A e.x (pitch j e.x i) v) : Phase.phase j (pitch j e.x i) v ≤ 1000000000000 := by
  have stamp := seed.start.le
  have warm : 2*j.s.high ≤ s := seed.floor
  have ok : 100000*j.s.high ≤ q := (mul_le_mul_of_nonneg_right
    (by norm_num : (100000:Time) ≤ 100002) zero_le).trans (le_add_self.trans stamp)
  obtain ⟨u,sum⟩ := exists_add_of_le ok
  rw [add_comm] at sum
  have wu : s ≤ u := le_of_add_le_add_right
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (100000:Time) ≤ 100002) zero_le) _).trans (stamp.trans sum.le))
  have elapsed : v ≤ u+10000000000*j.s.high := by
    apply endAt.trans
    rw [sum,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

  have span : v ≤ u+reachSpan j.s := by
    apply elapsed.trans
    rw [reachSpan]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show 10000000000 ≤ 10000000*j.s.Q by have := stockWidth j; omega)) zero_le) _
  have cover := seed.area.paid wu last (warm.trans wu) span
  have check (y : ℤ) (lim : |y-pitch j e.x i| ≤ 43*(j.s.B:ℤ)) :=
    cover.check i on y (by
      rw [(limits j.s).1,Nat.cast_mul]
      have q0 : 25*43 ≤ (j.s.Q:ℤ) := by have := stockWidth j; omega
      exact (mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℤ) ≤ 25)).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right q0 (by positivity)))
  have read : Slice j e.x (pitch j e.x i) u v :=
    ⟨seed.birth,elapsed,fun y _ lim => (check y lim).2⟩
  by_contra! far
  obtain ⟨y,near,h,range,live,_⟩ := Phase.middle e i read (fun y n => (check y n.2).1)
    mem (le_self_add.trans (sum.ge.trans first)) far
  refine seed.emptyWing stock sum.symm ?_ range live
  have bound : |pitch j e.x i-pitch j e.x n| ≤ 64*(j.s.B:ℤ) := by
    rw [show pitch j e.x i-pitch j e.x n = ((i:ℤ)-n)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right close (by positivity)
  refine (abs_sub_le _ (pitch j e.x i) _).trans ((add_le_add near bound).trans ?_)
  rw [←add_mul]
  norm_num

theorem low (early : q+1+6600000000*j.s.high ≤ v)
    (late : v ≤ q+1+3000000000000*j.s.high) :
    ∃ k < j.s.Q, 8*Phase.phase j (pitch j e.x k) v ≤ j.s.Q := by
  have W := seed.window
  obtain ⟨i,on,close,D,way⟩ := wingAt j e.x seed.stock.site
  let z := q+1+6600000000*j.s.high
  let y := pitch j e.x i
  have first : q+1 ≤ z := le_self_add
  have last := late.trans W.horizon
  have same (l) (dl : l ∈ Set.Icc z v) : belonging j.A e.x y l :=
    (W.side ⟨dl.1,dl.2.trans late⟩ way).1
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
  have age := seed.moved stock (le_self_add.trans first)
    ready (early.trans last) on close (same z ⟨le_rfl,early⟩)
  have limit : v ≤ q+1+3014000000000*j.s.high := late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have lane := W.throughout on first early limit
  have run := lane.run le_rfl early le_rfl (fun s h => (same s h).2)

  have units (A : Age j.s) (h : ℕ) : Stage.edgeAge h A ↔ Phase.dist A ≤ h := by
    unfold Stage.edgeAge Phase.dist
    omega
  have edge := (units (j.A.F (j.h y z)).age 1000000000000).mpr age
  have drift := j.edge_drift run (n:=3000000000000) (by
    rw [Nat.cast_ofNat]
    exact late.trans (add_le_add_left first _)) edge
  refine ⟨i,on,?_⟩
  have width := stockWidth j
  have near := (units _ _).mp drift
  change Phase.phase j (pitch j e.x i) v ≤ _ at near
  omega

end EdgeRead
end
end Gacs.Paper.Frontier.Cradle.Glass.Spring


