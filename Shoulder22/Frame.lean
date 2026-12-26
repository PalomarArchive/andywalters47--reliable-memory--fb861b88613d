module

public import Shoulder22.Pick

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
open Spine.Passage.Chain

theorem unit (j : MachineStage g) : 1 ≤ j.s.high := by
  unfold Level.high
  exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
    (scales_pos j.s.plan.large j.s.n).2.2)

theorem subterminal (no : ¬Terminal j e z b) (lo : z+50*j.s.high ≤ v)
    (hi : v ≤ b+1210*halfRead j.s) (here : belonging j.A e.x y v) :
    posAge j y v < j.s.U-1 := by
  have age : posAge j y v < j.s.U := (atCell j.A ⟨y,v⟩).age.isLt
  have ne : posAge j y v ≠ j.s.U-1 := fun eq => no ⟨y,v,lo,hi,here,eq⟩
  omega

/-- The survey starts two dwells before the initial four-dwell age test.
    Only the last stock, if present, supplies the exclusion at that test. -/
structure Frame (j : MachineStage g) (o : ℤ) (b z t s q : Time) (n : ℕ) : Prop where
  stock : Pick j o b z t q n
  birth : j.startBirth
  area : Coverage (g:=g) j o s t
  floor : 2*j.s.high ≤ s
  start : s+100002*j.s.high=q
  limit : q+1+3014000000000*j.s.high ≤ b+1210*halfRead j.s
  young : ∀ y v, s ≤ v → v ≤ q+1+3014000000000*j.s.high →
    belonging j.A o y v → posAge j y v < j.s.U-1
  window : Extended (g:=g) j o (q+1) t

namespace Route
variable (route : Route j e c X z x b)
include route

theorem frame (close : 16*z ≤ 16*b+halfRead j.s)
    (long : b+1300*halfRead j.s < e.v) (no : ¬Terminal j e z b) :
    ∃ s q n, Frame j e.x b z e.v s q n := by
  obtain ⟨q,n,stock⟩ := route.pick close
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
    have high := unit j
    rify at pos endAt wide high ⊢
    linarith only [pos,endAt,wide,high]
  have time := limit.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long.le)
  have young (y : ℤ) (v : Time) (early : s ≤ v)
      (late : v ≤ q+1+3014000000000*j.s.high) :=
    subterminal (y:=y) no (lo.trans early) (late.trans limit)
  exact ⟨s,q,n,stock,route.init,route.coverage lo le_rfl,floor,date.symm,limit,young,
    route.coverage (lo.trans sq) le_rfl,(Route.now e),first,stock.stop,time,
    fun v when y => young y v (sq.trans when.1) when.2⟩

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
