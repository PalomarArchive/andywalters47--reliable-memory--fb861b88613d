module

public import Wait.Ages
public import Wait.Wide
public import Wait.Carry

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. A whole row in Growing, dry from there to the next
capture: every column below the middle still carries at that capture the word it held. Nothing is
asked of the marks. -/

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
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a t w d E : Time} {i k M : ℕ}

/-- A dry strip is clean on every patch. -/
theorem Strip.patch (f : Strip j o d w E) (lo : 1000 ≤ i) (hi : i+1000 ≤ j.s.Q/2) (r : Bool) :
    Phase.Flank.Side j o r i w E := by
  have ed := f.flank lo hi r
  exact ⟨lo,hi,ed.floor,fun k loc => Phase.Flank.strips ed loc,
    fun k loc u v wu uv vE => Phase.Flank.front ed loc wu uv vE,
    fun k loc => Sprout.stamped f.row (edgeInside j.s (Phase.Flank.geom ed loc).1 r),
    fun k loc z date => Break.pitch_guard f.dry f.warm le_rfl _
      (edgeInside j.s (Phase.Flank.geom ed loc).1 r) z date⟩

theorem Strip.kept (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time)) (ME : (M:Time) ≤ E)
    (row : members j.r j.h o M)
    (late : j.s.growing+j.s.Q ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val)
    (none : ∀ c, (M:Time) ≤ c+j.s.high → c < E → ¬captures j.r j.h o c)
    (lo : 1000 ≤ i) (hi : i+1000 ≤ j.s.Q/2) :
    Caller.Protected (Ribbon.receiver305 g) j (Nineteen.place j.s o i) M E ∧
      j.s.growing ≤ posAge j (pitch j o i) M := by
  have wide := Debit.broadWidth j
  have ed := f.patch lo hi true
  have one := pitch_distance (n:=j.s.Q) row.2.1 (by omega : i < j.s.Q) _
    (by omega : j.s.Q/2 < j.s.Q) (by omega) (by omega)
  change (stateRow j.r j.h o M (j.s.Q/2)).age.val ≤ posAge j (pitch j o i) M+_ at one
  have top : j.s.growing ≤ posAge j (pitch j o i) M := by omega
  exact ⟨ed.keeps early ME le_rfl (idle_until f early ed early top row none),top⟩

/-- **The held word reaches the next capture.** -/
theorem Strip.wide (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time)) (ME : (M:Time) ≤ E)
    (row : members j.r j.h o M)
    (late : j.s.growing+j.s.Q ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val)
    (none : ∀ c, (M:Time) ≤ c+j.s.high → c < E → ¬captures j.r j.h o c)
    (scar : Fin 2 → ℕ) (x : j.U.S)
    (space : ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
        1000 ≤ Caller.offset j.s f k ∧ Caller.offset j.s f k+1000 ≤ j.s.Q/2)
    (word : ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
        let y := Nineteen.place j.s o (Caller.offset j.s f k)
        j.s.growing ≤ (j.cell (j.h y M)).2.core.val.age.val →
        (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h y M)).narrow
          (Slot.box Slot.hold (Scalar.rail j.s f)) =
        Ribbon.symbols j.s (Ribbon.receiver305 g).scale x f k) :
    Caller.WideHold (Ribbon.receiver305 g) j o E x := by
  refine ⟨scar,fun q away k => ?_⟩
  obtain ⟨lo,hi⟩ := space q away k
  have keep := f.kept early ME row late none lo hi
  exact ⟨M,keep.1,keep.2,word q away k keep.2⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.wide
