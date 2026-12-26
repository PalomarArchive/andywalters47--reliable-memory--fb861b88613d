module

public import Gacs.Paper.Frontier.DuetMatchGoal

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

/-- Both observed bands decode to the same data. The exception
sets do not add because both comparisons use exactly the same mask. -/
theorem readScar : ReadingGoal := by
  intro s r ok room x y scar source held
  obtain ⟨bits,agreed⟩ := source
  let code := RS.binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)
  have fixed (z : Ribbon.Ink) (good : ∀ p : Fin (checks s + 8), Twenty.outside scar p.val →
      Ribbon.wordAt (checks s) (degree s r) Slot.util z p = code.encode bits p) :
      RS.Wire.decode (n:=checks s) (t:=4) (Ribbon.wordAt (checks s) (degree s r) Slot.util z) =
        bits := by
    rw [RS.Wire.decode_exact (header_room s ok)]
    apply RS.binary_corrects
    refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
    intro p ne
    by_contra miss
    exact ne (good p (fun n q => miss ⟨n,q⟩))
  unfold Ribbon.readBand Ribbon.corrected Ribbon.direct
  rw [fixed y agreed,fixed x (fun p clear => (held p clear).trans (agreed p clear))]

#print axioms readScar

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

