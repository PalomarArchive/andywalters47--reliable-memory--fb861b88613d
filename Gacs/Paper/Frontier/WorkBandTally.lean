module

public import Gacs.Paper.Frontier.WorkBandBoundary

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


namespace Finish
def tally {S : Type} {p : Nineteen.Packet s S} {d : Set Time} {z : p.Data}
    {w : Block S s.Q} {f : Fin 3 → Set Time} (h : Twenty.separated s f)
    (v : Fin 3 → p.Data) (correct : ∀ l, v l = z) (writes : p.read w = p.code.encode z) :
    Twenty.Voted p d z w where
  rounds := f
  margin := h
  positions := fun _ => p.length+2*p.t
  vote l := p.code.encode (v l)
  right l _ i _ := congrArg (fun y => p.code.encode y i) (correct l)
  installed i _ k := by
    rw [writes]
    exact (Twenty.majority_correct _ 0 _ (fun l _ =>
      congrArg (fun y => p.code.encode y i k) (correct l))).symm

end Finish

end
end Gacs.Paper.Frontier.WorkBand
