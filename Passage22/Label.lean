module

public import Passage22.Coast

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

open Cradle.Glass.Span (Bulk label label_lt label_injective)

/-- The exceptional pitches pay once per block of M/8. -/
def bucket (j : MachineStage g) (s u : Time) := ⌊8*(u-s)/halfRead j.s⌋₊

theorem positive (j : MachineStage g) : 0 < halfRead j.s := by
  have size := Span.wide j
  have pos := Damage.positive j.s
  exact lt_of_lt_of_le (by positivity) size

theorem bucket_lt (j : MachineStage g) (lo : s ≤ u) (hi : u ≤ s+2*length j.s) :
    bucket j s u < 10000000000000000000000000000 := by
  have sub := tsub_add_cancel_of_le lo
  have pos := positive j
  have cap : 8*(u-s)/halfRead j.s < 10000000000000000000000000000 := by
    apply (div_lt_iff₀ pos).mpr
    unfold length at hi
    rify at pos sub hi ⊢
    linarith only [pos,sub,hi]
  have floor : (bucket j s u:Time) ≤ 8*(u-s)/halfRead j.s := Nat.floor_le zero_le
  exact_mod_cast floor.trans_lt cap

theorem bucket_near (j : MachineStage g) (lo : s ≤ u) (hi : s ≤ a)
    (eq : bucket j s u = bucket j s a) : 8*a ≤ 8*u+halfRead j.s := by
  have pos := positive j
  have floor : (bucket j s u:Time) ≤ 8*(u-s)/halfRead j.s := Nat.floor_le zero_le
  have ceil : 8*(a-s)/halfRead j.s < (bucket j s a:Time)+1 := Nat.lt_floor_add_one _
  rw [←eq] at ceil
  have gap := (div_lt_iff₀ pos).mp ceil
  have pay := (le_div_iff₀ pos).mp floor
  have left := tsub_add_cancel_of_le lo
  have right := tsub_add_cancel_of_le hi
  rify at left right gap pay ⊢
  linarith only [left,right,gap,pay]

def code (j : MachineStage g) (i : ℕ) (s u : Time) : ℕ :=
  if Bulk j.s i then i else j.s.Q+Span.label j.s i*10000000000000000000000000000+bucket j s u

theorem code_lt (j : MachineStage g) (site : i < j.s.Q)
    (date : u ∈ Set.Icc s (s+2*length j.s)) : code j i s u < 2*j.s.Q := by
  unfold code
  split
  · omega
  rename_i out
  have width := Debit.broadWidth j
  have lbl := label_lt site out
  have time := bucket_lt j date.1 date.2
  omega

theorem code_eq (j : MachineStage g) (site : i < j.s.Q) (there : k < j.s.Q)
    (left : u ∈ Set.Icc s (s+2*length j.s)) (right : a ∈ Set.Icc s (s+2*length j.s))
    (eq : code j i s u = code j k s a) :
    i = k ∧ (Bulk j.s i ∨ 8*a ≤ 8*u+halfRead j.s) := by
  have low := bucket_lt j left.1 left.2
  have high := bucket_lt j right.1 right.2
  unfold code at eq
  split_ifs at eq with x y y
  · exact ⟨eq,.inl x⟩
  · omega
  · omega
  have same : Span.label j.s i = Span.label j.s k := by omega
  exact ⟨label_injective site there x y same,.inr (bucket_near j left.1 right.1 (by omega))⟩

/-- Attach each label to the actual read time even if its output is later. -/
def Recorded (j : MachineStage g) (o : ℤ) (s : Time) (l : Fin (2*j.s.Q)) (u : Time) :=
  u ∈ Set.Icc s (s+2*length j.s) ∧ ∃ i v, Debit.Loss j o i u v ∧ code j i s u = l.val

theorem Coast.near (f : Coast j o d w t s) {l : Fin (2*j.s.Q)}
    (one : Recorded j o s l u) (two : Recorded j o s l a) : a < u+j.s.high := by
  obtain ⟨left,i,v,first,tag⟩ := one
  obtain ⟨right,k,b,second,other⟩ := two
  obtain ⟨rfl,inside⟩ := code_eq j first.site second.site left right (tag.trans other.symm)
  by_contra! late
  have span := first.read.short.le.trans late
  have paid := left.1.trans first.read.before.le
  apply first.gone
  rcases inside with bulk|close
  · exact (f.long bulk second paid span right.2).2
  exact (Span.shortPrior f.init f.dry (f.warm.trans (le_self_add.trans (f.early.trans paid)))
    second span ((add_le_add_left right.2 _).trans f.tail)
    (close.trans (add_le_add_left (mul_le_mul_of_nonneg_left first.read.before.le zero_le) _))).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
