module

public import Onset22.Dusk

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



/-- Only a dry and spent suffix with the actual terminal cohort.
There is no upper bound on the strike or the end of stock. -/
structure Strip (j : MachineStage g) (e : j.New) (b z q : Time) : Prop where
  init : j.startBirth
  clear : j.clearBand e.x (z+40*j.s.high) e.v
  after : max b z+250000*j.s.high ≤ q
  spent : Spent (g:=g) j e.x (q+1) e.v

theorem bulk (inside : Dusk.Bulk j.s i) : Span.Bulk j.s i := by
  unfold Dusk.Bulk at inside
  unfold Span.Bulk
  omega

def start (j : MachineStage g) (q : Time) := q+1+20000000000*j.s.high

def heated (j : MachineStage g) (o : ℤ) (s : Time) (i : ℕ) : Prop :=
  belonging j.A o (pitch j o i) s ∧ j.s.Q ≤ 8*Phase.phase j (pitch j o i) s

def fullHeat (j : MachineStage g) (o : ℤ) (s : Time) : Prop :=
  ∀ i, Dusk.Bulk j.s i → heated j o s i

def peak (j : MachineStage g) (o : ℤ) (s : Time) : Prop :=
  ∀ i, Dusk.Bulk j.s i → belonging j.A o (pitch j o i) s ∧
    Pace.threshold j.s ≤ Phase.phase j (pitch j o i) s

theorem peak.heat (hot : peak j o s) : fullHeat j o s := by
  intro i inside
  obtain ⟨mem,hi⟩ := hot i inside
  unfold Pace.threshold at hi
  exact ⟨mem,by omega⟩

namespace Strip
variable (f : Strip j e b z q)
include f

omit f in
theorem now (e : j.New) : cohort j.r j.h e.x e.v :=
  e.cap.1.2.2

theorem warm : z+40*j.s.high+10*j.s.high ≤ q+1 := by
  have late := (add_le_add_left (le_max_right _ _) _).trans f.after
  have pos := Damage.positive j.s
  rify at pos late ⊢
  linarith only [pos,late]

theorem from_owner : b ≤ start j q :=
  (le_max_left _ _).trans (le_self_add.trans (f.after.trans (le_self_add.trans le_self_add)))

theorem from_hit : z+6600000000*j.s.high ≤ start j q := by
  have late := (add_le_add_left (le_max_right _ _) _).trans f.after
  have pos := Damage.positive j.s
  unfold start
  rify at pos late ⊢
  linarith only [pos,late]

theorem rate (inside : Dusk.Bulk j.s i) (early : start j q ≤ s) (done : s ≤ e.v)
    (here : heated j e.x s i) : Pace.LocalRate j e.x (pitch j e.x i) s e.v :=
  Span.localRate f.clear f.warm f.spent (Strip.now e) (bulk inside) early done here.1 here.2

end Strip
end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
