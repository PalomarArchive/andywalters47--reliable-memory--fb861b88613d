module

public import Blackout22.Rate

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

open Spine.Passage
variable {T : Time}
namespace Prefix
variable (f : Prefix j o c X z x b T q E)
include f

/-- Each of the ≤300 shifts stays in a quiet sector. -/
theorem strip {D : Bool} (lo : 1000 ≤ m) (hi : m+1000 ≤ j.s.Q/2)
    (far : 2000*(j.s.B:ℤ) ≤ |X-pitch j o (Spine.edge j.s D m)|) :
    Phase.Shore.Strip j o D m q E := by
  refine ⟨lo,hi,f.warm,f.area,f.spent,?_⟩
  intro k loc v first last
  unfold Stage.around at loc
  have on := edgeInside j.s (show k < j.s.Q by omega) D
  have side : sector j.s o (pitch j o (Spine.edge j.s D k)) D := by
    apply (Reach.atSide _ _ _ _).mpr
    refine ⟨on,?_⟩
    cases D <;> simp [Twelve.center,Spine.edge] <;> omega
  have close := (Cross.pitchNear j o (Spine.edge j.s D m) (Spine.edge j.s D k) 300).mpr
    (by cases D <;> simp [Spine.edge] <;> omega)
  have dist : 1000*(j.s.B:ℤ) ≤ |X-pitch j o (Spine.edge j.s D k)| := by
    have tri := abs_sub_le X (pitch j o (Spine.edge j.s D k)) (pitch j o (Spine.edge j.s D m))
    rw [abs_sub_comm (pitch j o (Spine.edge j.s D k))] at tri
    omega
  exact f.visits on side dist first (last.trans f.done)

theorem localRate (inside : Span.Bulk j.s i) (far : 2000*(j.s.B:ℤ) ≤ |X-pitch j o i|)
    (early : q+20000000000*j.s.high ≤ s) (margin : s+5000000000*j.s.high ≤ E)
    (here : belonging j.A o (pitch j o i) s) (hot : j.s.Q ≤ 8*Phase.phase j (pitch j o i) s) :
    Pace.LocalRate j o (pitch j o i) s E := by
  obtain ⟨m,lo,hi,D,rfl⟩ := inside.position
  exact Phase.Shore.localRate (f.strip lo hi far)
    (Break.pitch_guard f.dry f.cq le_rfl) early margin here hot

theorem prior (init : j.startBirth) (inside : Span.Bulk j.s i)
    (far : 2000*(j.s.B:ℤ) ≤ |X-pitch j o i|) (loss : Debit.Loss j o i u v)
    (early : q+20000000000*j.s.high ≤ l) (span : l ≤ u)
    (late : u+100000000000000*j.s.high ≤ E)
    (short : u ≤ l+(Long.cost j.s:Time)*j.s.high) :
    belonging j.A o (pitch j o i) l := by
  have done := le_self_add.trans late
  refine Long.prior loss init ⟨fun read a b z => Dawn.actual read a b z,?_⟩ short span ?_
  · intro r date here hot a b ab bu ra br ba
    have margin : r+5000000000*j.s.high ≤ E :=
      (add_le_add date.2 (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans late
    exact f.localRate inside far (early.trans date.1) margin
      here (by omega) a b ab (bu.trans done) ra br ba
  exact Break.pitch_guard f.dry (f.cq.trans (le_self_add.trans early)) done i inside.site

end Prefix

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
