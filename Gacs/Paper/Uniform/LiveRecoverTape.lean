module

public import Gacs.Paper.Uniform.LiveRecoverScratch

/-! §19.1. One level-independent solver with explicit counts for local field instructions and sweeps. The physical job uses the same two sizes throughout. Every concatenation consumes its own elapsed time. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

inductive Tape where
  | empty
  | localOp (dst : Register) (code : Expr)
  | collect (dst : Register)
  | join (l r : Tape)

namespace Tape

def instructions : Tape → ℕ
  | .empty => 0
  | .localOp _ a => a.steps+1
  | .collect _ => 2
  | .join l r => instructions l + instructions r

def sweeps : Tape → ℕ
  | .empty | .localOp .. => 0
  | .collect _ => 1
  | .join l r => sweeps l + sweeps r

def fee (n w : ℕ) (q : Tape) :=
  q.sweeps * fieldSum n w + q.instructions * Parity.charge w

def emit (n w : ℕ) : Tape → Job
  | .empty => fun _ _ => {}
  | .localOp a u => applyTo w a u
  | .collect a => distribute n w a
  | .join l r => thenJob (fee n w l) (emit n w l) (emit n w r)

def atEnd (d n t : ℕ) (p : Tape) := t+fee n (RS.width d) p
def Executes (d n : ℕ) (x : Trace) (t : ℕ) (p : Tape) :=
  Plays (widthOf d n) x t (fee n (RS.width d) p) (emit n (RS.width d) p)

variable {w : ℕ} {x : Trace} {a b : Register} {u : Expr} {p q : Tape}

theorem priceTogether (n w : ℕ) (p q : Tape) :
    fee n w (.join p q) = fee n w p + fee n w q := by
  rw [fee,instructions,sweeps,add_mul,add_mul,fee,fee];omega

theorem afterJoin (d n t : ℕ) (p q : Tape) :
    atEnd d n t (.join p q) = atEnd d n (atEnd d n t p) q := by
  rw [atEnd,priceTogether,← Nat.add_assoc]
  rfl

theorem afterEmpty (d n t : ℕ) : atEnd d n t .empty = t := by
  simp [atEnd,fee,sweeps,instructions]

theorem Executes.both (h : Executes d n x t (.join p q)) :
    Executes d n x t p ∧ Executes d n x (atEnd d n t p) q := by
  rw [Executes,priceTogether,emit] at h
  exact split_run h

theorem endLocal (d n t : ℕ) (a : Register) (u : Expr) :
    atEnd d n t (.localOp a u) = t + lengthOf (RS.width d) u := by
  simp [atEnd,fee,instructions,sweeps,lengthOf]

theorem Executes.locally (h : Executes d n x t (.localOp a u)) :
    RunsOn d n x t a u := by
  simpa only [Executes,fee,instructions,sweeps,emit,zero_mul,Nat.zero_add,RunsOn,lengthOf] using h

theorem priceCollect (a : Register) : fee n w (.collect a) = delay n w := by
  rw [fee,sweeps,instructions,one_mul,delay,fieldSum];omega

theorem Executes.travel (h : Executes d n x t (.collect a)) :
    Spreads d n x t a := by
  rw [Executes,priceCollect,emit] at h;exact h

def off (b : Register) : Tape → Prop
  | .empty => True
  | .localOp a _ | .collect a => b ≠ a
  | .join p q => off b p ∧ off b q

theorem Executes.frozen (h : Executes d n x t p) (s : Saved b) (ok : off b p) :
    slot d n x (atEnd d n t p) b = slot d n x t b := by
  induction p generalizing t with
  | empty => rw [afterEmpty]
  | localOp a u => rw [endLocal];exact kept h.locally ok
  | collect a => rw [atEnd,priceCollect];exact h.travel.frozen s ok
  | join p q ih ik =>
    rw [afterJoin]
    exact (ik h.both.2 ok.2).trans (ih h.both.1 ok.1)

theorem Executes.applied (h : Executes d n x t (.localOp a u)) (room : u.height ≤ 16)
    (g : Fin n) :
    slot d n x (atEnd d n t (.localOp a u)) a g = u.eval g.val (localBank d x t g.val) := by
  rw [endLocal];exact executed h.locally room g

end Tape

end Gacs.Paper.Uniform.Live.Recover.Tree

