module

public import Gacs.Paper.Frontier.CallerRails

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
namespace Field

def portsAt (P : Tower) : ∀ n, Ten.Input (P.floor n).S → Ten.Input View
  | 0,arg => looks (Physical.old (neighborhood P.low (triple P arg)))
  | n+1,arg => looks (Access.input (upper P n arg).blur)

def tape (P : Tower) : ∀ n, (P.floor n).S → Nine.Full Uniform.device.work
  | 0,x => (siteLetter P.low x.1).2.1.1
  | n+1,x => (Access.input (Turn.Powered.view (s:=P.lev n)
      (a:=P.slots n) (fun _ => x) 0)).center.tape

def terminal (P : Tower) (n : ℕ) (x : (P.floor n).S) :=
  decide (tape P n x 1 = Nine.binaryLetter true)

theorem mask (x : Sample) (r : Bool)
    (live : (x.data.side r).2.1.kind = .member) : x.blur.data.side r = x.data.side r := by
  have lit : Fourteen.seenLetter (Upper.alphabet x.s (Upper.aux x.bottom x.slots)) (x.data.side r) := by
    change (x.data.side r).2.1.kind ≠ .vac ∧ (x.data.side r).2.1.kind ≠ .latent
    rw [live];decide
  exact ite_eq_left lit

end Field
end
end Gacs.Paper.Frontier.Caller
