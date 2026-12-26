module

public import Reach22.Panel

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}

/-- E may be any early date whose full lower tests finish before z. -/
structure Before (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ) (z : Time) (x : ℤ)
    (b E : Time) : Prop where
  route : Spring.Route j e c X z x b
  done : E ≤ e.v
  fee : E+20*j.s.high ≤ z
  early : E ≤ b+5000*halfRead j.s

/-- The last stock is chosen over a prefix, with b as base. -/
structure StockEnd (j : MachineStage g) (o : ℤ) (b E q : Time) (n : ℕ) : Prop where
  site : n < j.s.Q
  after : b+250000*j.s.high ≤ q
  mark : q = b+250000*j.s.high ∨ Stock j o (pitch j o n) q (15000000*j.s.Q)
  stop : Spent (g:=g) j o (q+1) E

theorem StockEnd.bq (pick : StockEnd j o b E q n) : b ≤ q := le_self_add.trans pick.after

theorem StockEnd.base (pick : StockEnd j o b E q n) : b+10*j.s.high ≤ q+1 :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
    (pick.after.trans le_self_add)

namespace Before
variable (f : Before j e c X z x b E)
include f

theorem base : c+10*j.s.high ≤ b :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans f.route.gap

theorem floor : 4*j.s.high ≤ b := f.route.earlyFloor.le.trans (le_self_add.trans f.base)

theorem area : Coverage (g:=g) j e.x b E := by
  have room : 2*j.s.high ≤ c :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans f.route.earlyFloor.le
  obtain ⟨l,date⟩ := exists_add_of_le room
  rw [add_comm] at date
  have dry := (f.route.cluster.pre f.done f.fee).dry date.symm le_rfl
  have lc : l ≤ c := le_self_add.trans date.ge
  exact (Damage.checked_from dry).later ((add_le_add_left lc _).trans f.base)

theorem reserve (lo : b+6600000000*j.s.high ≤ h) (stop : h ≤ E) :
    Nineteen.reserve j.s j.L j.h e.x h := by
  rintro y first last ⟨u,near,bad⟩
  have pos := Damage.positive j.s
  have bc := f.base
  refine f.route.cluster.pre f.done f.fee u ?_ y ?_ (last.trans (add_le_add_left stop _)) bad
  · rw [Ten.in_I] at near
    simp only [Bool.false_eq_true,ite_false] at near
    unfold Stage.reach
    omega
  rify at bc first lo pos ⊢
  linarith only [bc,first,lo,pos]

end Before
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
