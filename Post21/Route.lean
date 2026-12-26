module

public import Post21.Pin
public import Reset21.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

structure Route (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (z : Time) (x : ℤ) (b : Time) : Prop where
  init : j.startBirth
  last : LastStamp j e.x c e.v
  cluster : Cluster j e.x c e.v X z
  owner : LastOwner (g:=g) j e.x x b e.v
  far : z+2000*halfRead j.s ≤ b

namespace Route
variable (route : Route j e c X z x b)
include route

theorem anchor : c ≤ z+8*j.s.high := by
  rcases route.cluster.anchor with eq|hit
  · rw [eq];exact le_self_add
  exact hit.2.1.le

theorem late : c < b := by
  have lo := route.far
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  apply route.anchor.trans_lt
  rify at lo size pos ⊢;linarith only [lo,size,pos]

theorem area : Coverage (g:=g) j e.x (z+50*j.s.high) e.v := by
  have cov := checked_from route.cluster.dry
  rw [show z+50*j.s.high = z+40*j.s.high+10*j.s.high by ring]
  exact cov

omit route in
theorem now (e : j.New) : cohort j.r j.h e.x e.v :=
  e.cap.1.2.2

theorem reserve (h : Time) (after : b ≤ h) (done : h ≤ e.v) :
    Nineteen.reserve j.s j.L j.h e.x h := by
  rintro y lo hi ⟨u,near,bad⟩
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have far := route.far
  have margin : z+40*j.s.high+56000001*j.s.high ≤ b := by
    rify at size pos far ⊢;linarith only [size,pos,far]
  have bound := lt_of_add_lt_add_right ((margin.trans after).trans_lt lo)
  refine route.cluster.dry u ?_ y (bound.trans_le le_self_add) (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
