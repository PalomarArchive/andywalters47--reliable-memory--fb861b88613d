module

public import Blackout22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blackout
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

open Thrust (length bucket bucket_lt bucket_near)

def Standard (j : MachineStage g) (o X : ℤ) (i : ℕ) :=
  Span.Bulk j.s i ∧ 2000*(j.s.B:ℤ) ≤ |X-pitch j o i|

def corner (s : Level) (i : ℕ) : ℕ :=
  if Span.Bulk s i then 5000+i%5000 else Span.label s i

theorem corner_lt (site : i < j.s.Q) : corner j.s i < 10000 := by
  unfold corner
  split
  · omega
  rename_i out
  have := Span.label_lt site out
  omega

theorem corner_eq (site : i < j.s.Q) (there : k < j.s.Q)
    (left : ¬Standard j o X i) (right : ¬Standard j o X k)
    (eq : corner j.s i = corner j.s k) : i = k := by
  unfold corner at eq
  split_ifs at eq with a b b
  · have near : |X-pitch j o i| < 2000*(j.s.B:ℤ) := lt_of_not_ge fun h => left ⟨a,h⟩
    have near' : |X-pitch j o k| < 2000*(j.s.B:ℤ) := lt_of_not_ge fun h => right ⟨b,h⟩
    have dist : |pitch j o i - pitch j o k| ≤ (↑(4000 : ℕ):ℤ)*j.s.B := by
      have tri := abs_sub_le (pitch j o i) X (pitch j o k)
      rw [abs_sub_comm (pitch j o i) X] at tri
      omega
    have := (Cross.pitchNear j o i k 4000).mp dist
    omega
  · have := Span.label_lt there b;omega
  · have := Span.label_lt site a;omega
  exact Span.label_injective site there a b eq

def code (j : MachineStage g) (o X : ℤ) (i : ℕ) (s u : Time) : ℕ :=
  if Standard j o X i then i else j.s.Q+corner j.s i*10000000000000000000000000000+bucket j s u

theorem code_lt (j : MachineStage g) (o X : ℤ) (site : i < j.s.Q)
    (date : u ∈ Set.Icc s (s+2*Thrust.length j.s)) : code j o X i s u < 2*j.s.Q := by
  unfold code
  split
  · omega
  have width := Debit.broadWidth j
  have lbl := corner_lt site
  have time := bucket_lt j date.1 date.2
  omega

theorem code_eq (site : i < j.s.Q) (there : k < j.s.Q)
    (left : u ∈ Set.Icc s (s+2*Thrust.length j.s)) (right : a ∈ Set.Icc s (s+2*Thrust.length j.s))
    (eq : code j o X i s u = code j o X k s a) :
    i = k ∧ (Standard j o X i ∨ 8*a ≤ 8*u+halfRead j.s) := by
  have low := bucket_lt j left.1 left.2
  have high := bucket_lt j right.1 right.2
  unfold code at eq
  split_ifs at eq with x y y
  · exact ⟨eq,.inl x⟩
  · omega
  · omega
  have same : corner j.s i = corner j.s k := by omega
  exact ⟨corner_eq site there x y same,.inr (bucket_near j left.1 right.1 (by omega))⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
