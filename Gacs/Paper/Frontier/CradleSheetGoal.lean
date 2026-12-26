module

public import Gacs.Paper.Frontier.CradleBank
public import Gacs.Paper.S17Control
public import Gacs.Paper.Frontier.Opening

/-! §14.8 and §19.13. The paid first-print strip of a real germ or growth arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen
/-- Real lower inspection over the intended writer positions.
No age, kind or sibling condition on any other site. -/
def Survey {p : Design} {δ : ℝ} (r : Stage p δ) (o : ℤ) (a b : Time) :=
  ∀ k < r.s.Q, Search r.s r.L r.h (Nineteen.place r.s o k) a b

def SheetGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o x : ℤ} {a t u : Time}
    {m : ℕ}, funded r.s → Survey r o a t →
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o →
    Mature (atCell r.A ⟨x,t⟩) m → m ≤ 1000000*r.s.Q →
    a+r.s.high < u → u+oldLag r.s r.s.Q ≤ t →
    ∀ k < r.s.Q, Dye r.A (Nineteen.place r.s o k) o a u (atCell r.A ⟨x,t⟩).color

end
end Gacs.Paper.Frontier.Cradle.Splice

