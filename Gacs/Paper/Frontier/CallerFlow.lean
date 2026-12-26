module

public import Gacs.Paper.Frontier.CallerProvided

/-! §§12,19.11. A real full member carries its raw local pitch. Projecting the call to an order and one narrow register gives a source equation for that pitch. Wipe has its own marker, so no data are inferred from it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}

theorem pitch {t : Time} (band : members j.r j.h o t) (on : i < j.s.Q) :
    (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.addr.val = i := by
  let h := (stateRow j.r j.h o t i).toHead
  have g : Twelve.legal h := (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.property
  have r := (inner_iff 0 h).mp ((Twelve.placed 0 h g).1 (band.2.2 i on).2)
  have n : Twelve.index h = (i:ℤ) := band.1.2 i on
  exact (Int.emod_eq_of_lt r.1 r.2).symm.trans n

def stamped (k : ℕ) (y : j.L.S) :=
  if saved a j y % 4 = 1 then none else some (saved a j y,(bank a.frame j.n y).narrow k)

end
end Gacs.Paper.Frontier.Caller

