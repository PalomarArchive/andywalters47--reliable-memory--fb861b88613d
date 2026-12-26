module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankApplied
public import Gacs.Paper.Frontier.CrossingApplied
public import Gacs.Paper.Frontier.CallerSynthesis

/-! §§19.7,19.11–12. The Hold bank after the tally on a passage with two fed passes: at every
column it is the code of the new word, the marked bank summed with the majority of the three
pulse banks. This is the form of `Caller.Field.retained` that holds for the present writer;
it needs the two fed passes, a clean input and a continuing response. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}
variable (data : Two j o lo hi x) (clean : j.proper x)
  (old : x.center.2.1.kind ≠ .vac) (alive : (j.U.Tr x).1.kind ≠ .vac)
include b data clean old alive

/-- One Hold bit at the end of the passage. -/
theorem holdBit (p : Place j.s) (c : Digit j.s a.degree) :
    (Crossing.memory a j o (column p c) hi).narrow (Slot.box Slot.hold (upper p)) =
      atBit a j p c ((packet a j).code.encode
        (Ribbon.scalarInput j.s a.degree (Finish.toss a j o lo hi,j.U.Tr x))) := by
  have keep : (WorkBand.issued a j x).kind ≠ .vac := by
    rw [Finish.issuedExact a j clean];exact alive
  have physical := Crossing.proved a j b data (.inr keep)
  dsimp only at physical
  rw [decide_eq_false old] at physical
  obtain ⟨arm,⟨snap,dt,av⟩,op⟩ := physical
  have facts := accepted a j b clean data arm dt av
  refine Eq.trans ?_ (joinBit a j (Finish.toss a j o lo hi,j.U.Tr x) p c).symm
  refine ((op old snap dt av).1 (column p c) (below a j p c) (upper p)).trans ?_
  apply combine
  · rw [observedBit,facts.1]
  intro r
  rw [observedBit,facts.2 r]

/-- The same in the indexing of the Caller layer: the Hold rails are the code of one word. -/
theorem holdWord (f : Scalar.Symbols j.s) (c : Scalar.Bits j.s a.degree) :
    Caller.held a j (Caller.Field.atPitch a j o hi (Caller.offset j.s f c)) (Scalar.rail j.s f) =
      Caller.Field.encoded j.s a.scale
        (RS.Stripes.split (Ribbon.scalarInput j.s a.degree (Finish.toss a j o lo hi,j.U.Tr x)) 0)
        f c := by
  have side : Scalar.rail j.s f = upper f := by
    unfold Scalar.rail upper
    by_cases h : f.val < checks j.s
    · rw [decide_eq_true h,decide_eq_false (not_not.mpr h)];rfl
    · rw [decide_eq_false h,decide_eq_true h];rfl
  rw [side]
  refine (holdBit a j b data clean old alive f c).trans ?_
  change RS.Stripes.stripe (RS.Stripes.encode (degree j.s a.degree)
    (Header.identity (checks j.s) 1) (header_room j.s a.scale)
    (Ribbon.scalarInput j.s a.degree (Finish.toss a j o lo hi,j.U.Tr x)) f) 0 c = _
  rw [RS.Stripes.encode,RS.Stripes.parallel,RS.Stripes.stripe_bundle]
  rfl

#print axioms holdBit
#print axioms holdWord

end
end Gacs.Paper.Frontier.WorkBand.Banks
