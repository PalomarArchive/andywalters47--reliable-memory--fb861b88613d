module

public import Gacs.Paper.Frontier.WorkBandDigit
public import Gacs.Paper.Frontier.Bridge

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


/-- The color of the cell at the color address. In a full row it is the color of all cells. -/
def rowHue (j : Stage D δ) (o : ℤ) (t : Time) : Bool :=
  (D.toTower.cell j.n (j.h (point j o (Desk.inkAt j.s)) t)).2.core.val.color

/-- At most one repetition may lack a valid feed. An occupied center has the color of the row. -/
def Two (j : Stage D δ) (o : ℤ) (lo hi : Time) (z : Ten.Input j.U.S) :=
  (∀ l r : Fin 3, l ≠ r → Feeds j o lo hi l z ∨ Feeds j o lo hi r z) ∧
    (z.center.2.1.kind ≠ .vac → j.hueOf z.center = rowHue j o lo)

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

def issued (z : Ten.Input j.U.S) :=
  (machine (Live.Recover.Receiver.literal 305 128)).updated (message a.frame j.n z)

end
end Gacs.Paper.Frontier.WorkBand
