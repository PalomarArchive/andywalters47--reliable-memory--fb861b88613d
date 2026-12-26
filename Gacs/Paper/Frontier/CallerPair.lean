module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.CallerInterval

/-! §19.11. A wrong Hold output separates into a Wipe broadcast or two ordered real encoder source errors. Every output, input and command used to state the error is read on the actual line. -/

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
variable {h : Fin 3} {d r c q v : Time}

structure BadCopy (x : ℤ) (i : ℕ) (d r p y : Time) (bit : Bool) (l : Fin 3) (wanted : Bool) : Prop where
  copy : Copy a j x i d r p y bit l
  miss : (bank a.frame j.n (j.h x p)).narrow (Live.Caller.Last.input bit) ≠ wanted

def separated (x : ℤ) (i : ℕ) (c d r : Time) (bit wanted : Bool) :=
  chosen a j (j.h x c)%4 = 1 ∨
    chosen a j (j.h x c)%4 ≠ 1 ∧ ∃ l h : Fin 3, l < h ∧ ∃ p y q z,
      BadCopy a j x i d r p y bit l wanted ∧ y + 2095715*j.s.high < q ∧
      BadCopy a j x i d r q z bit h wanted

variable (strip : j.RimStrip o u b m) (time : u+j.s.high ≤ b)
include strip time

end
end Gacs.Paper.Frontier.Caller

