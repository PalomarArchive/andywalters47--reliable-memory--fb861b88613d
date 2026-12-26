module

public import Blank22.Price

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
theorem cluster_of (recent : e.v ≤ c+2*j.s.next.high) (hit : Hit j e.x c e.v X h) :
    Cluster j e.x c e.v X h := by
  let l := c-5*j.s.high
  have pos := Damage.positive j.s
  have room : 8*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  have paid : j.protectedBand e.x e.a l e.v := by
    apply j.flank_watch e.wideAt (by simp)
    · have left : c ≤ l+5*j.s.high := le_tsub_add
      have low : e.a+j.s.next.high < e.v := e.late
      have high := recent
      rify at room left low high ⊢
      linarith only [room,left,low,high]
    have high : e.v ≤ e.a+2*j.s.next.high := e.soon
    rify at room high pos ⊢
    linarith only [room,high,pos]
  have strip {y : ℤ} {q : Time} (bad : Hit j e.x c e.v y q) :
      j.strike e.x l e.v y q := by
    refine ⟨bad.1,?_,bad.2.2⟩
    rcases le_total c (5*j.s.high) with early|late
    · unfold l
      rw [tsub_eq_zero_of_le early]
      exact add_pos_of_nonneg_of_pos zero_le (mul_pos (by norm_num) pos)
    have eq : l+5*j.s.high = c := tsub_add_cancel_of_le late
    have low := bad.2.1
    rify at eq low ⊢
    linarith only [eq,low]
  exact ⟨.inr hit,fun bad => j.near_hit paid (strip hit) (strip bad)⟩

theorem cluster_exists (recent : e.v ≤ c+2*j.s.next.high) :
    ∃ X h, Cluster j e.x c e.v X h := by
  by_cases any : ∃ X h, Hit j e.x c e.v X h
  · obtain ⟨X,h,hit⟩ := any
    exact ⟨X,h,cluster_of recent hit⟩
  exact ⟨e.x,c,.inl rfl,fun {y q} hit => (any ⟨y,q,hit⟩).elim⟩


theorem book_cluster (e : j.New) : ∃ X z, Cluster j e.x (bookStart j e.v) e.v X z :=
  cluster_exists (book_recent j e.v)

theorem startup_band (j : MachineStage g) (X : ℤ)
    (late : 200*j.s.high < z+8*j.s.high) (endAt : z ≤ 3*j.s.next.high) :
    Ten.band (Eleven.size j.s.plan.large j.s.n)
      (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.point X z) := by
  have lo : (1:ℝ) ≤ upper j.s.plan.R j.s.n := by
    exact_mod_cast (scales_pos j.s.plan.large j.s.n).2.2
  rw [← NNReal.coe_lt_coe] at late
  rw [← NNReal.coe_le_coe] at endAt
  simp only [Level.high,Level.next] at late endAt
  push_cast at late endAt
  simp only [Ten.band,Eleven.size,Ten.point,neg_neg]
  constructor
  · linarith! only [Nat.lt_floor_add_one (z:ℝ),late,lo]
  · linarith! only [endAt,Nat.floor_le z.prop]

theorem startup_clear (recent : e.v ≤ c+2*j.s.next.high) (startup : c = 200*j.s.high)
    (hit : Damage.Hit j e.x c e.v X z) : False := by
  have pos := Damage.positive j.s
  have fee : 56000001*j.s.high ≤ j.s.next.high := le_add_self.trans (loss_room j)
  have low : e.a+j.s.next.high < e.v := e.late
  have stop := hit.2.2.1
  have endAt : z ≤ 3*j.s.next.high := by
    rify at pos fee recent startup stop ⊢;linarith only [pos,fee,recent,startup,stop]
  have active : Ten.active j.s.next.high e.a z := by
    refine ⟨?_,endAt.trans le_add_self⟩
    rify at low recent startup fee pos ⊢
    linarith only [low,recent,startup,fee,pos,NNReal.coe_nonneg z]
  have loc : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*X ∧ 10*X < 10*e.x+31*(j.s.next.B:ℤ) := by
    have reach := hit.1
    unfold Stage.reach at reach
    omega
  have late := hit.2.1
  rw [startup] at late
  have mark : Nineteen.marked j.s j.L j.h X z :=
    Ten.band_boot ((Ten.damage_iff ..).mpr hit.2.2.2) (startup_band j X late endAt)
  exact e.wideAt.clear active loc.1 loc.2 ((marked_iff j.r j.h X z).mpr mark)
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
