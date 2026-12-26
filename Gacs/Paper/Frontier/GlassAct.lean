module

public import Gacs.Paper.Frontier.GlassRun

/-! §§11.6, 19.5. The proof may execute on the full tracks. Its projection is literally the installed-width trajectory on all inputs, including every one of the intervening rows. The two films use identical scheduled coins. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

open Turn.Powered
variable {a : Upper.Sizes} {p : Access.Plan} {m : ℕ}

def reduce (z : Line s a) : Line s (WidthZero.thin a) :=
  fun x => WidthZero.letter s a (z x)

theorem acts (v : Literal p m) (z : Line s a) (c : ℕ → ℤ → Bool) (t : ℕ) :
    reduce (Turn.Powered.run (machine v) z c t) =
    Turn.Powered.run (machine v) (reduce z) c t := by
  induction t with
  | zero => rfl
  | succ t e =>
    rw [Turn.Powered.run,Turn.Powered.run,← e]
    funext x
    exact Prod.ext rfl (WidthZero.transition ((machine v).rules Template.calls)
      (Template.settings s a) (Turn.Powered.view (Turn.Powered.run (machine v) z c t) x).data)

def operating {P : Tower} {n : ℕ} (v : Literal p m) (d : Seed (P.lev n))
    (t : ℕ) : ℤ → (P.floor (n+1)).S :=
  Turn.Powered.run (machine v) (reduce (d.line v 0)) (fun j => d.coins (j+1)) t

theorem observe (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (t : ℕ) (x : ℤ) :
    window P n v d x t =
      fun i => operating (P:=P) (n:=n) v d t (x+i.val) := by
  funext i
  exact congrFun (acts v (d.line v 0) (fun j => d.coins (j+1)) t) (x+i.val)


end Ribbon
end
end Gacs.Paper.Frontier

