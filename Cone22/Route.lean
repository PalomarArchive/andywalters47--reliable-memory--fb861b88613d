module

public import Cone22.Pin
public import Cone22.Terminal
public import Recent22.Result
public import Gacs.Paper.Frontier.DuetImpactBroad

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
structure Route (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (z : Time) (x : ℤ) (b : Time) : Prop where
  init : j.startBirth
  last : LastStamp j e.x c e.v
  cluster : Cluster j e.x c e.v X z
  owner : LastOwner (g:=g) j e.x x b e.v
  late : c < b
  horizon : e.v ≤ z+100000000000000*j.s.high
  clock : e.v+600*halfRead j.s ≤ b+(j.s.compute:Time)*j.s.low

namespace Route
variable (route : Route j e c X z x b)
include route

omit route in
theorem now (e : j.New) : cohort j.r j.h e.x e.v :=
  e.cap.1.2.2

theorem earlyFloor : 4*j.s.high < c :=
  route.cluster.old_enough route.init route.last


theorem gap : c+600*halfRead j.s < b := by
  by_contra! short
  have on : 0 < j.s.Q := by have := stockWidth j;omega
  exact route.owner.1.2 _ c route.late (by rw [mul_assoc];exact short)
    (Sprout.stamped route.last.stamp.1.2.2 on)

theorem prePaid (start : c+10*j.s.high ≤ a) (stop : p ≤ e.v) (fee : p+20*j.s.high ≤ z)
    (span : p ≤ a+reachSpan j.s) : PaidRow (g:=g) j e.x a p := by
  obtain ⟨l,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ c from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans route.earlyFloor.le)
  rw [add_comm] at eq
  have dry := (route.cluster.pre stop fee).dry eq.symm le_rfl
  have low : l ≤ c := le_self_add.trans eq.ge
  exact (checked_from dry).paid ((add_le_add_left low _).trans start) le_rfl
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans
      (le_add_self.trans start)) span

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Cone
