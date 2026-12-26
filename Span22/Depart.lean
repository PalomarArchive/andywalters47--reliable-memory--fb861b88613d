module

public import Span22.Rate
public import Span22.Long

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

/-- Both inward coordinates, with the same 1000-pitch tip and middle margins. -/
def Bulk (s : Level) (i : ℕ) :=
  1000 ≤ i ∧ i+1000 < s.Q ∧ (i+1000 ≤ s.Q/2 ∨ s.Q-1-i+1000 ≤ s.Q/2)

theorem Bulk.site {s : Level} (inside : Bulk s i) : i < s.Q := (Nat.lt_add_of_pos_right
  (by decide : 0 < 1000)).trans inside.2.1

theorem Bulk.position {s : Level} (inside : Bulk s i) :
    ∃ m, 1000 ≤ m ∧ m+1000 ≤ s.Q/2 ∧ ∃ d, i = Spine.edge s d m := by
  rcases inside with ⟨lo,hi,mid|mid⟩
  · exact ⟨i,lo,mid,true,rfl⟩
  exact ⟨s.Q-1-i,by omega,mid,false,by simp [Spine.edge]; omega⟩

theorem floor (warm : d+10*j.s.high ≤ w) : 4*j.s.high ≤ w :=
  (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 10) zero_le).trans (le_add_self.trans warm)

/-- Both wings get the same rate at a physical member observation.
The warmth threshold is Q/8. No assumed phase on the opposite wing. -/
theorem localRate (dry : j.clearBand o d t) (warm : d+10*j.s.high ≤ w)
    (spent : Spent (g:=g) j o w t) (row : cohort j.r j.h o t)
    (inside : Bulk j.s i) (early : w+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (pitch j o i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (pitch j o i) s) :
    Pace.LocalRate j o (pitch j o i) s t := by
  obtain ⟨m,lo,hi,b,rfl⟩ := inside.position
  have ed : Phase.Flank.Strip j o b m w t :=
    ⟨lo,hi,floor warm,(Damage.checked_from dry).later warm,spent,row⟩
  exact Phase.Flank.localRate ed (Break.pitch_guard dry warm le_rfl) early done here hot

/-- Charge the two premises of Long.prior by Dawn and the actual
two-wing rate. Shortening the ending date changes no observation. -/
theorem prior (init : j.startBirth) (dry : j.clearBand o d t) (warm : d+10*j.s.high ≤ w)
    (spent : Spent (g:=g) j o w t) (row : cohort j.r j.h o t)
    (inside : Bulk j.s i) (loss : Debit.Loss j o i u v)
    (early : w+20000000000*j.s.high ≤ l) (span : l ≤ u) (done : u ≤ t)
    (short : u ≤ l+(Long.cost j.s:Time)*j.s.high) :
    belonging j.A o (pitch j o i) l := by
  refine Long.prior loss init ⟨fun read a b z => Dawn.actual read a b z,?_⟩ short span ?_
  · intro r date here hot a b ab bu ra br ba
    exact localRate dry warm spent row inside (early.trans date.1) (date.2.trans done)
      here (by omega) a b ab (bu.trans done) ra br ba
  exact Break.pitch_guard dry (warm.trans (le_self_add.trans early)) done i inside.site

/-- The first loss leaves an actual nonmember at l. No pitch can
then have another loss within M/8, even at a tip or the middle. -/
theorem shortPrior (init : j.startBirth) (dry : j.clearBand o d t)
    (warm : d+10*j.s.high ≤ l) (loss : Debit.Loss j o i u v)
    (span : l ≤ u) (late : u+100000000000000*j.s.high ≤ t)
    (short : 8*u ≤ 8*l+halfRead j.s) :
    belonging j.A o (pitch j o i) l := by
  have safe := Break.pitch_guard dry warm late i loss.site
  have path : Recall.Path j o (pitch j o i) l u l :=
    ⟨Dawn.no_reverse j o l u,le_rfl,.inl safe⟩
  obtain ⟨k,_,mark⟩ := (Recall.from_loss loss).origin init path short le_self_add span
    (fun p date => safe p ⟨date.1,date.2.trans le_self_add⟩)
  exact mark.home

end
end Gacs.Paper.Frontier.Cradle.Glass.Span
