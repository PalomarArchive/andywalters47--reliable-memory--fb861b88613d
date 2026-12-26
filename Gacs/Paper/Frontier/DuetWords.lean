module

public import Gacs.Paper.Frontier.DuetTransport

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

/-- The two physically selected launches recover identical three
arguments. This says nothing yet about their adjacency tags, or about
which original letter was stored when the upper task was captured. -/
theorem words : WordsGoal := by
  intro g j e s r k p q first next order y
  obtain ⟨time,one|⟨_,between⟩⟩ := range g s p q first next order
  · exact continuous p q time one y
  have left : s.cb 0 ≤ p.b := by
    rw [first.2.2.1]
    by_cases same : r = 0
    · rw [same]
    have far := gap j.s p.core.size p.deck.room (show (0:Fin 3) < r by omega)
    exact ((s.compute 0).right.ordered (s.compute r).left (by omega)).le.trans
      (s.compute r).order.le
  have dry : ¬risk (completed e).window (s.ca 0) (s.cb 0) := by
    rintro ⟨x,bad,high,_⟩
    exact (between x bad).1.not_ge (high.trans (add_le_add_left left _))
  obtain ⟨z,start⟩ := firstRecord s dry
  exact (transport start first y).trans (transport start next y).symm

#print axioms words

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

