module

public import Recent22.Pin
public import Post21.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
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
  far : z+2000000*j.s.high ≤ b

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

theorem reserve (h : Time) (after : b+6600000000*j.s.high ≤ h) (done : h ≤ e.v) :
    Nineteen.reserve j.s j.L j.h e.x h := by
  rintro y lo hi ⟨u,near,bad⟩
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have far := route.far
  have margin : z+40*j.s.high+56000001*j.s.high ≤ b+6600000000*j.s.high := by
    rify at pos far ⊢;linarith only [pos,far]
  have bound := lt_of_add_lt_add_right ((margin.trans after).trans_lt lo)
  refine route.cluster.dry u ?_ y (bound.trans_le le_self_add) (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

theorem read (restart : ResetOrigin j e) :
    ∃ r, r < b ∧ b < r+j.s.high ∧ TerminalRead j e.x x r b := by
  have pos := Damage.positive j.s
  have scale := Glass.Barrier.huge j
  have late := route.far
  have older := route.anchor
  have floor : 3*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans
      ((route.cluster.old_enough route.init route.last).le.trans route.late.le)
  rcases restart.1 x b floor route.owner.1 with ⟨Y,p,site,lo,hi,bad⟩|⟨_,seen⟩
  · obtain ⟨k,on,addr⟩ := Cradle.Splice.spot route.owner.1.1
    have reach : j.reach e.x Y := by
      rw [addr] at site
      have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
        rw [(limits j.s).1,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
      exact in_reach (y:=Y) j on (by omega)
    have head : c < p+8*j.s.high := by
      rify at pos late older lo ⊢;linarith only [pos,late,older,lo]
    have close := (route.cluster.close
      ⟨reach,head,hi.trans (add_le_add_left route.owner.2.1 _),bad⟩).2.1
    rify at pos late lo close;linarith only [pos,late,lo,close]
  exact seen


theorem resetDate : ∃ s, s+200000*j.s.high = b := by
  have fee : 200000*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (200000:Time) ≤ 2000000) zero_le).trans
      (le_add_self.trans route.far)
  obtain ⟨s,h⟩ := exists_add_of_le fee
  exact ⟨s,(add_comm _ _).trans h.symm⟩

theorem start (date : s+200000*j.s.high = b) : z+50*j.s.high ≤ s := by
  have far := route.far
  have pos := Damage.positive j.s
  rify at pos far date ⊢;linarith only [pos,far,date]

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
