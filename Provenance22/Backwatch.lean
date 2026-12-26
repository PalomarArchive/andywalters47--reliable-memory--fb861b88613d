module

public import Provenance22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Backwatch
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

open Blank

theorem prior_watch (last : LastStamp j e.x c e.v)
    (hit : Hit j e.x c e.v X z) (late : e.v+halfRead j.s < z+j.s.next.high) :
    j.s.next.high < c+3*j.s.high ∧ Cluster j e.x (c-j.s.next.high+200*j.s.high) e.v X z := by
  have pos := Damage.positive j.s
  have size := Blank.room j
  have fee := Blank.reserveCost j
  have price := Blank.duration j
  have low : e.a+j.s.next.high < e.v := e.late
  have high : e.v ≤ e.a+2*j.s.next.high := e.soon
  have recent := last.recent
  have stop := hit.2.2.1
  have time : 200*j.s.high < z+8*j.s.high := by
    rify at pos low late size ⊢
    linarith only [pos,low,late,size,NNReal.coe_nonneg e.a]
  have first : j.s.next.high < c+3*j.s.high := by
    by_contra! bad
    have endAt : z ≤ 3*j.s.next.high := by
      rify at bad recent stop ⊢
      linarith only [bad,recent,stop]
    have active : Ten.active j.s.next.high e.a z := by
      refine ⟨?_,endAt.trans le_add_self⟩
      rify at low recent bad pos ⊢
      linarith only [low,recent,bad,pos,NNReal.coe_nonneg z]
    have loc : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*X ∧ 10*X < 10*e.x+31*(j.s.next.B:ℤ) := by
      have reach := hit.1
      unfold Stage.reach at reach
      omega
    have mark : Nineteen.marked j.s j.L j.h X z :=
      Ten.band_boot ((Ten.damage_iff ..).mpr hit.2.2.2) (startup_band j X time endAt)
    exact e.wideAt.clear active loc.1 loc.2 ((marked_iff j.r j.h X z).mpr mark)
  refine ⟨first,?_⟩
  let d := c-j.s.next.high+200*j.s.high
  let a := c-j.s.next.high+195*j.s.high
  have dc : d ≤ c := by
    unfold d
    rcases le_total c j.s.next.high with l|l
    · rw [tsub_eq_zero_of_le l]
      rify at fee price size first pos ⊢
      linarith only [fee,price,size,first,pos]
    have left := tsub_add_cancel_of_le l
    rify at fee price size left pos ⊢
    linarith only [fee,price,size,left,pos]
  have paid : j.protectedBand e.x e.a a e.v := by
    apply j.flank_watch e.wideAt (by simp)
    · have left : c ≤ c-j.s.next.high+j.s.next.high := le_tsub_add
      unfold a
      rify at low left recent pos ⊢
      linarith only [low,left,recent,pos]
    rify at high pos size fee price ⊢
    linarith only [high,pos,size,fee,price]
  have near {y : ℤ} {q : Time} (bad : Hit j e.x d e.v y q) : j.strike e.x a e.v y q := by
    refine ⟨bad.1,?_,bad.2.2⟩
    have when := bad.2.1
    unfold d at when
    unfold a
    rify at when ⊢
    linarith only [when]
  have right : Hit j e.x d e.v X z := ⟨hit.1,dc.trans_lt hit.2.1,hit.2.2⟩
  exact ⟨.inr right,fun bad => j.near_hit paid (near right) (near bad)⟩


end
end Gacs.Paper.Frontier.Cradle.Glass.Backwatch

