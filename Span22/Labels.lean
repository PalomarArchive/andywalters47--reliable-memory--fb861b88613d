module

public import Span22.Depart

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Span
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
open Spine

open Shoulder (Pick)
open Spine.Passage.Chain

variable {m : ℕ}

/-- Each exceptional site gets its own number. The outer tips
use the first 2000 and the middle uses the remaining range. -/
def label (s : Level) (i : ℕ) : ℕ :=
  if i < 1000 then i else if s.Q ≤ i+1000 then 1000+(s.Q-1-i)
  else 2000+(i+1100-s.Q/2)

theorem label_lt {s : Level} (site : i < s.Q) (out : ¬Bulk s i) : label s i < 5000 := by
  unfold Bulk at out
  unfold label
  split_ifs <;> omega

theorem label_injective {s : Level} (site : i < s.Q) (there : k < s.Q)
    (_out : ¬Bulk s i) (other : ¬Bulk s k) (eq : label s i = label s k) : i = k := by
  unfold Bulk at _out other
  unfold label at eq
  split_ifs at eq <;> omega

/-- The exceptional pitches receive fresh labels for successive
blocks of attempts. Floor division keeps partial blocks. -/
def chunk (s : Level) (k : ℕ) := (k*100000000000000)/s.Q

theorem chunk_lt {s : Level} (bound : k ≤ 2*s.Q) : chunk s k < 1000000000000000 := by
  have q := (stages s).1
  exact (Nat.div_lt_iff_lt_mul (show 0 < s.Q by omega)).mpr (by omega)

theorem chunk_near {s : Level} (eq : chunk s k = chunk s n) :
    n*100000000000000 < k*100000000000000+s.Q := by
  have q := (stages s).1
  have one := Nat.div_add_mod (k*100000000000000) s.Q
  have two := Nat.div_add_mod (n*100000000000000) s.Q
  have cap := Nat.mod_lt (n*100000000000000) (show 0 < s.Q by omega)
  unfold chunk at eq
  rw [eq] at one
  omega

def labels (s : Level) := s.Q+5000*1000000000000000

def code (s : Level) (i k : ℕ) : ℕ :=
  if Bulk s i then i else s.Q+label s i*1000000000000000+chunk s k

theorem code_lt {s : Level} (site : i < s.Q) (bound : k ≤ 2*s.Q) : code s i k < labels s := by
  unfold code labels
  split
  · omega
  rename_i outside
  have low := label_lt site outside
  have high := chunk_lt bound
  omega

theorem same_code {s : Level} (site : i < s.Q) (there : m < s.Q)
    (left : k ≤ 2*s.Q) (right : n ≤ 2*s.Q) (eq : code s i k = code s m n) :
    i = m ∧ (Bulk s i ∨ chunk s k = chunk s n) := by
  have low := chunk_lt left
  have high := chunk_lt right
  unfold code at eq
  split_ifs at eq with x y y
  · exact ⟨eq,.inl x⟩
  · omega
  · omega
  have same : label s i = label s m := by omega
  exact ⟨label_injective site there x y same,.inr (by omega)⟩

theorem too_many (j : MachineStage g)
    (assign : Fin (2*j.s.Q+1) → Fin (labels j.s)) (inj : Function.Injective assign) : False := by
  have price := Fintype.card_le_of_injective assign inj
  rw [Fintype.card_fin,Fintype.card_fin] at price
  unfold labels at price
  have room := Debit.broadWidth j
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Span
