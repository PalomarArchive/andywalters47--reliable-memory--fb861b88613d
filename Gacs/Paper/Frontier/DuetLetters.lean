module

public import Gacs.Paper.Frontier.DuetLetterRead

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

/-- For a struck task retain the mask, rather than obtaining a second
error allowance from successful decoding. -/
theorem Letters.digits (e : j.Task) (ink : Letters (g:=g) j e.x e.u dye scar) :
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e) := by
  let A := Ribbon.receiver305 g
  refine ⟨Ribbon.padded j.s A.degree (asleep j.s dye),?_⟩
  intro f away
  funext k
  let i := Caller.offset j.s f k
  have on : i < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  have eq := Caller.link A.frame j.n (Nineteen.block j.s j.L j.h e.x e.u) i on
    (Slot.box Slot.util (Scalar.rail j.s f))
  have done := eq.trans (ink f away k)
  have width := Height.width j.s A.scale
  dsimp only [Ribbon.wordAt]
  rw [show RS.width (degree j.s A.degree)*f.val = 54*j.s.P*f.val from congrArg (· * f.val) width]
  by_cases l : f.val < checks j.s
  · rw [ite_eq_left l]
    erw [Scalar.rail,decide_eq_false (not_not.mpr l)] at done
    exact done
  rw [ite_eq_right l]
  erw [Scalar.rail,decide_eq_true l] at done
  exact done

theorem readLetters : LettersGoal := by
  refine ⟨?_,?_,?_⟩
  · intro first g j init seen run x t born cap rest
    obtain ⟨d,m,ink⟩ := first g j init seen run x t born cap rest
    exact ⟨_,congrArg (fun y : j.U.S => y.2.1) ink.word⟩
  · intro later g j init seen e rest
    obtain ⟨d,m,ink⟩ := later g j init seen e rest
    have q := e.hit.2.2.2.trans ink.word
    unfold Newborn.Impression
    rw [q]
    rfl
  intro struck g j e wet init s strike prev due
  obtain ⟨d,m,shield,ink⟩ := struck g e wet init s strike prev due
  exact ⟨m,shield,ink.digits e⟩

theorem fromLetters (ink : StruckLetters) : Predecessor :=
  fromBirth birthDemand (readLetters.2.2 ink)

#print axioms readLetters
#print axioms fromLetters

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

