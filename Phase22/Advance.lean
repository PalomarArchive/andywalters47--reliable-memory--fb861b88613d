module

public import Phase22.Clearing

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {w : Time}

def Budget (j : MachineStage g) (y : ℤ) (b t : Time) :=
  (phase j y t:Time)*j.s.high ≤ 3000*halfRead j.s+50000*(t-b)

/-- Advance by one five-billion-dwell step of the induction. Earlier
    values at this one site suffice, including any occupied cold sites. -/
theorem advance (e : j.New) (i : ℕ) (init : j.startBirth)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (past : b ≤ u) (ready : a+100006*j.s.high ≤ u)
    (date : t = u+9000000000*j.s.high)
    (last : t ≤ e.v) (here : belonging j.A e.x (pitch j e.x i) t)
    (earlier : ∀ v, u ≤ v → v+5000000000*j.s.high ≤ t →
      belonging j.A e.x (pitch j e.x i) v → Budget j (pitch j e.x i) b v) :
    Budget j (pitch j e.x i) b t := by
  let y := pitch j e.x i
  let m := u+4000000000*j.s.high
  let C := 3000*halfRead j.s + 50000*(m-b)
  let D := ⌊C/j.s.high⌋₊
  have pos := Damage.positive j.s
  have close : m+5000000000*j.s.high = t := by unfold m;rw [date];ring
  have cap (v : Time) (early : u ≤ v) (stop : v+5000000000*j.s.high ≤ t)
      (mem : belonging j.A e.x y v) : phase j y v ≤ D := by
    have pay := earlier v early stop mem
    have order : v ≤ m := le_of_add_le_add_right (stop.trans close.ge)
    apply Nat.le_floor
    apply (le_div_iff₀ pos).mpr
    exact pay.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (tsub_le_tsub_right order _) zero_le) _)
  have bound : phase j y t ≤ D+200000000000000 := by
    by_contra! large
    have light : 1000000000000 < phase j y t := by omega
    have first : a+2*j.s.high+100004*j.s.high ≤ u := by
      rw [add_assoc,←add_mul,show (2:Time)+100004=100006 by norm_num]
      exact ready
    have rim := corridor e i init ed first (le_self_add.trans date.ge) last date.le here light
    exact large.not_ge (epoch rim date cap here)
  have fit : (D:Time)*j.s.high ≤ C := (le_div_iff₀ pos).mp (Nat.floor_le zero_le)
  have bm : b ≤ m := past.trans le_self_add
  have shift : t-b = m-b+5000000000*j.s.high := by
    rw [←close,add_comm m,add_tsub_assoc_of_le bm,add_comm]
  unfold Budget
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) zero_le) ?_
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul,shift,mul_add,← add_assoc]
  exact add_le_add fit (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (by norm_num) zero_le)

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
