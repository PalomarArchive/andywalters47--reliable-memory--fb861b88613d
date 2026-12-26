module

public import Gacs.Paper.Frontier.ShelterDeck

/-! §19.5. Recover both side inputs and exactly the chosen central
word at the transmitted pitches. The home-side equality is assumed
only after decoding. No pointwise codeword equality is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



open Caller.Field Live.Parity.Height Live.Recover



namespace Record
variable (p : Record e r) (z : Ten.Input j.U.S)

def before (y : Fin 3) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
    (Serving.snap j e.x p.dates (jobBegin j.s r y))

theorem words (home : p.home = z.center) (side : ∀ d, z.side d = p.seen d)
    (y : Fin 3) :
    Desk.narrow (Desk.raw (message (Ribbon.receiver305 g).frame j.n z) y.val) =
      Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (p.before y) := by
  fin_cases y
  · have h := Post.enlarged (s:=j.s) (k:=Physical.slots j.s) (z.side false)
    refine h.trans ?_
    rw [side false]
    rfl
  · have h := Post.enlarged (s:=j.s) (k:=Physical.slots j.s) z.center
    refine h.trans ?_
    rw [←home]
    rfl
  have h := Post.enlarged (s:=j.s) (k:=Physical.slots j.s) (z.side true)
  refine h.trans ?_
  rw [side true]
  rfl

theorem supply (home : p.home = z.center) (side : ∀ d, z.side d = p.seen d) :
    bareArguments j e.x p.a p.b r z := by
  intro i _ small w date early late l y
  let q : Fin (wordLength j.s) := ⟨i,Nat.lt_succ_of_le small⟩
  have got := p.corrected y q date early late
  refine got.trans ?_
  have out := p.words z home side y
  change _ = Upper.readBit (Desk.narrow (Desk.raw (message (Ribbon.receiver305 g).frame j.n z) y.val)) q.val
  rw [out]
  symm
  exact dite_eq_left q.isLt

end Record

#print axioms Record.supply
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
