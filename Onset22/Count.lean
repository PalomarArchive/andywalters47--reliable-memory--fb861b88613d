module

public import Onset22.Run

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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

open Shoulder (Pick)
open Spine.Passage.Chain



variable {m : ℕ}

/-- The middle exclusion extends 1100 pitches on each side. The same
exceptional labels as Span still suffice. -/
theorem outside {s : Level} (on : i < s.Q) (no : ¬Dusk.Bulk s i) : Span.label s i < 5000 := by
  unfold Dusk.Bulk at no
  unfold Span.label
  split_ifs <;> omega

theorem injective {s : Level} (on : i < s.Q) (there : k < s.Q)
    (_no : ¬Dusk.Bulk s i) (other : ¬Dusk.Bulk s k)
    (eq : Span.label s i = Span.label s k) : i = k := by
  unfold Dusk.Bulk at _no other
  unfold Span.label at eq
  split_ifs at eq <;> omega

theorem limit (j : MachineStage g) (le : k ≤ 5000) :
    Span.slot j.s u k ≤ u+30000000000000000*j.s.high := by
  have scale := mul_le_mul_of_nonneg_right
    (show (k:Time) ≤ 5000 by exact_mod_cast le) (show 0 ≤ 4000000000000*j.s.high from zero_le)
  have pos := Damage.positive j.s
  unfold Span.slot
  rify at scale pos ⊢
  linarith only [scale,pos]

theorem block_zero (j : MachineStage g) (le : k ≤ 5000) : Span.chunk j.s k = 0 := by
  have wide := Debit.broadWidth j
  exact Nat.div_eq_of_lt (by omega)

structure Charge (j : MachineStage g) (o : ℤ) (u : Time) (k n : ℕ) (s t : Time) : Prop
    extends Span.Record j o u k n s t where
  cap : k ≤ 5000
  edge : ¬Dusk.Bulk j.s n

namespace Interval
variable (f : Interval j e b z q u a i)
include f

theorem charge (le : k ≤ 5000) (hit : ExitIn j e.x (Span.slot j.s u k)) :
    ∃ n s t, Charge j e.x u k n s t := by
  obtain ⟨y,s,t,date,event⟩ := hit
  obtain ⟨n,site,rfl⟩ := Cradle.Splice.spot event.here
  have wide := Debit.broadWidth j
  refine ⟨n,s,t,⟨by omega,date,site,event.called,event.here,event.gone,event.ending,event.doomed⟩,le,?_⟩
  intro inside
  have first : u ≤ s := le_self_add.trans (le_self_add.trans date.1)
  have last : s ≤ u+30000000000000000*j.s.high+3014000000000*j.s.high :=
    date.2.trans (add_le_add_left (limit j le) _)
  have bound : s ≤ a := by
    have room := f.room
    have pos := Damage.positive j.s
    rify at last room pos ⊢
    linarith only [last,room,pos]
  have hot := (f.warmAt _ ⟨first,bound⟩ _ inside).2
  change j.s.Q ≤ 8*min (posAge j (pitch j e.x n) s) (j.s.U-posAge j (pitch j e.x n) s) at hot
  have endAt : posAge j (pitch j e.x n) s = j.s.U-1 := event.ending.1
  omega

theorem distinct (one : Charge j e.x u k n s t) (two : Charge j e.x u m n r v)
    (lt : k < m) : False := by
  have last : r ≤ u+30000000000000000*j.s.high+3014000000000*j.s.high :=
    two.date.2.trans (add_le_add_left (limit j two.cap) _)
  have done : r+100000000000000*j.s.high ≤ e.v := by
    have room := f.room.trans f.done
    have pos := Damage.positive j.s
    rify at last room pos ⊢
    linarith only [last,room,pos]
  have past : u ≤ t := le_self_add.trans one.toRecord.early
  have warm := f.toStrip.warm.trans (le_self_add.trans (f.early.trans past))
  have short := one.toRecord.close two.toRecord ((block_zero j one.cap).trans (block_zero j two.cap).symm)
  exact one.event.gone (Span.shortPrior f.init f.clear warm two.event
    (one.toRecord.separated two.toRecord lt) done short).2

theorem window :
    ∃ W, u ≤ W ∧ W ≤ u+30000000000000000*j.s.high ∧ ¬ExitIn j e.x W := by
  by_contra absent
  have select (k : Fin 5001) : ∃ n s t, Charge j e.x u k.val n s t := by
    have small : k.val ≤ 5000 := Nat.le_of_lt_succ k.isLt
    apply f.charge small
    by_contra no
    exact absent ⟨_,le_self_add.trans le_self_add,limit j small,no⟩
  choose n s t recd using select
  let tag : Fin 5001 → Fin 5000 := fun k =>
    ⟨Span.label j.s (n k),outside (recd k).event.site (recd k).edge⟩
  have inj : Function.Injective tag := by
    intro k m eq
    have same : Span.label j.s (n k) = Span.label j.s (n m) := congrArg Fin.val eq
    have key := injective (recd k).event.site (recd m).event.site (recd k).edge (recd m).edge same
    have one := recd k
    rw [key] at one
    rcases lt_trichotomy k.val m.val with lt|tie|gt
    · exact (f.distinct one (recd m) lt).elim
    · exact Fin.ext tie
    exact (f.distinct (recd m) one gt).elim
  have impossible := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_fin,Fintype.card_fin] at impossible
  omega

end Interval
end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
