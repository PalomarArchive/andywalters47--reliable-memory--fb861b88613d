module

public import Gacs.Paper.Frontier.CallerSearch

/-! §19.11. When we trace a later copy back to its source, the earlier candidate can be traced with it. A repeated or reversed clock does not permit arbitrary splicing of the two observations. -/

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

theorem pairing {m n : ℕ} {α β : Type} {p q : j.L.S → α} {f g : j.L.S → β}
    (hi : directed a j i n p q) (lo : directed a j i m f g) (earlier : m < n) :
    directed a j i n (fun y => (p y,f y)) (fun y => (q y,f y)) := by
  intro y y' act live kept on day
  dsimp only
  rw [hi act live kept on day,lo act live kept on (earlier.le.trans day),
    ite_eq_right (show height a j y ≠ m by omega)]
  split <;> rfl

theorem timeline (v : valid j.s i bit) (lt : l < h) :
    firing j.s l i bit < firing j.s h i bit :=
  (Live.Caller.Last.scheduled l a.scale v).2.trans
    ((Live.Caller.Last.ordered (show l.val + 1 ≤ h.val from lt)).trans_lt
      (Live.Caller.Last.scheduled h a.scale v).1)

theorem span (v : valid j.s i bit) (l : Fin 3) :
    j.s.process < firing j.s l i bit ∧ firing j.s l i bit + 1 < Live.Caller.due j.s := by
  refine ⟨(Live.Caller.Last.calendar l a.scale v).1,?_⟩
  have x := (Live.Caller.Last.scheduled l a.scale v).2.trans_le
    (Live.Caller.Last.ordered l.isLt)
  exact (Nat.succ_le_of_lt x).trans_lt (Live.Caller.Last.last j.s)

def hitAt (k : ℕ) (x : ℤ) (q : Time) (word : ℕ) (value : Bool) :=
  saved a j (j.h x q) = word ∧ (bank a.frame j.n (j.h x q)).narrow k = value

theorem entered {k : ℕ} {word : ℕ} {value : Bool}
    (h : stamped a j k (j.h x q) = some (word,value)) :
    hitAt a j k x q word value := by
  unfold stamped at h
  split at h
  · contradiction
  exact Prod.mk.inj (Option.some.inj h)

structure Copy (x : ℤ) (i : ℕ) (d r q v : Time) (bit : Bool) (l : Fin 3) : Prop where
  edge : Edge a j x d r q v (firing j.s l i bit)
  pre : hitAt a j (Live.Caller.Last.input bit) x q
    (saved a j (j.h x r)) (passes a j (j.h x r) bit l)
  post : hitAt a j (slot l bit) x v
    (saved a j (j.h x r)) (passes a j (j.h x r) bit l)

end
end Gacs.Paper.Frontier.Caller

