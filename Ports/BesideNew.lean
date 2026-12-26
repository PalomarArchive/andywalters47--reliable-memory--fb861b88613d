module

public import Ports.Fresh

/-! CLAUDE_1, 24 December 2026. §§8, 19.5, 20.3. **A first capture beside a wide guard.** `Stage.New` puts the centre of its
guard at most one body away, so that the guard also covers the reach of the next colony. The proof of `seal_at` looks at the
reach of its own colony only. `Stage.First` asks for a centre at most two bodies away, which is enough for that. The five
lemmas of the proof which use the guard are proved here for `First`; their texts are those of Fork21, Loss21, Blank22 and
Provenance22. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty
open scoped Classical Control
noncomputable section
namespace Stage
section
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A wide guard centered at most two bodies away. It covers the reach of a colony at `x`. -/
def beside (x : ℤ) (a : Time) : Prop :=
  ∃ c, |x-c| ≤ 2*(j.s.next.B:ℤ) ∧ Twenty.guarded j.r j.h c a true

variable {j} in
theorem beside.clear {x z : ℤ} {a t : Time} (wide : j.beside x a) (act : Ten.active j.s.next.high a t)
    (lo : 10*x-11*(j.s.next.B:ℤ) ≤ 10*z) (hi : 10*z < 10*x+21*(j.s.next.B:ℤ)) :
    decoded j.r j.h z t ∉ j.U.L.bad := by
  obtain ⟨c,near,held⟩ := wide
  intro bad
  refine held t act ⟨z,?_,bad⟩
  change z ∈ Ten.I j.s.next.B c true
  rw [Ten.in_I]
  rw [abs_le] at near
  simp only [ite_true]
  omega

variable {j} in
theorem beside.side {x o : ℤ} {a : Time} (wide : j.beside x a) (near : |o-x| ≤ (j.s.next.B:ℤ)) :
    Twenty.guarded j.r j.h o a false := by
  rintro t act ⟨z,inside,bad⟩
  change z ∈ Ten.I j.s.next.B o false at inside
  rw [Ten.in_I] at inside
  rw [abs_le] at near
  simp only [Bool.false_eq_true,ite_false] at inside
  exact wide.clear act (by omega) (by omega) bad

theorem beside_watch {x : ℤ} {a b r₀ : Time} (clear : j.beside x r₀)
    (start : r₀+3*j.s.high < a+2*j.s.next.high)
    (stop : b+3*j.s.high ≤ r₀+3*j.s.next.high) : j.protectedBand x r₀ a b := by
  obtain ⟨c,near,held⟩ := clear
  exact j.arm_visible held near start stop

/-- A first capture beside a wide guard: the site read vacant just before it. -/
structure First where
  x : ℤ
  a : Time
  v : Time
  wideAt : j.beside x a
  late : a+j.s.next.high < v
  soon : v ≤ a+2*j.s.next.high
  cap : captures j.r j.h x v
  old : leftValue (decoded j.r j.h) x v j.U.L.vacancy.vac

theorem First.openAt {j : Stage p d} (e : j.First) : Twenty.guarded j.r j.h e.x e.a false :=
  e.wideAt.side (by simp)

end
end Stage
end
end Gacs.Paper.Frontier

section
namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

variable {s : Level} {g : Goal} {j : MachineStage g} {o : ℤ} {b r t v : Time}

theorem GapDates.protection_beside {e : j.First} (gap : GapDates j e.x r e.v)
    (wide : j.beside e.x e.a) :
    j.protectedBand e.x e.a (r+32*j.s.high) (r+Nineteen.lookback j.s-32*j.s.high) := by
  apply j.beside_watch wide
  · have early : e.a < r+2*j.s.next.high :=
      (le_self_add.trans_lt e.late).trans_le gap.recent
    have more : 3*j.s.high ≤ 32*j.s.high :=
      mul_le_mul_of_nonneg_right (by norm_num) zero_le
    rw [add_right_comm r]
    exact add_lt_add_of_lt_of_le early more
  have late : r+Nineteen.lookback j.s-32*j.s.high ≤ e.a+2*j.s.next.high :=
    (tsub_le_self.trans gap.finish).trans e.soon
  have span : 3*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  exact (add_le_add late span).trans_eq (by ring)

end
end Gacs.Paper.Frontier.Cradle.Glass
end

section
namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.First}


/-- The eight-H margin covers all tests used to derive the initial
four-H lower bound on the capture. -/
theorem cluster_beside (last : LastStamp j e.x c e.v) (hit : Hit j e.x c e.v X h) :
    Cluster j e.x c e.v X h := by
  let l := c-5*j.s.high
  have pos := positive j.s
  have room : 8*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  have paid : j.protectedBand e.x e.a l e.v := by
    apply j.beside_watch e.wideAt
    · have left : c ≤ l+5*j.s.high := le_tsub_add
      have low : e.a+j.s.next.high < e.v := e.late
      have high := last.recent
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

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
end

section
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


variable {e : j.First} {d s : Time} {scar : Fin 2 → ℕ}
theorem cluster_beside (recent : e.v ≤ c+2*j.s.next.high) (hit : Hit j e.x c e.v X h) :
    Cluster j e.x c e.v X h := by
  let l := c-5*j.s.high
  have pos := Damage.positive j.s
  have room : 8*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  have paid : j.protectedBand e.x e.a l e.v := by
    apply j.beside_watch e.wideAt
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

end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
end

section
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


variable {e : j.First} {d s : Time} {scar : Fin 2 → ℕ}
theorem startup_beside (recent : e.v ≤ c+2*j.s.next.high) (startup : c = 200*j.s.high)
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
  have loc : 10*e.x-11*(j.s.next.B:ℤ) ≤ 10*X ∧ 10*X < 10*e.x+21*(j.s.next.B:ℤ) := by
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
end

section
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


variable {e : j.First} {d s : Time} {scar : Fin 2 → ℕ}

open Blank

theorem prior_beside (last : LastStamp j e.x c e.v)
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
    have loc : 10*e.x-11*(j.s.next.B:ℤ) ≤ 10*X ∧ 10*X < 10*e.x+21*(j.s.next.B:ℤ) := by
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
    apply j.beside_watch e.wideAt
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
end

