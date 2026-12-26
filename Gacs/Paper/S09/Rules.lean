module

public import Gacs.Paper.S09.Computation

/-! §§9.2, 9.5–9.9. Parallel rules use the same old triple.
An accumulator is used only to commit writes by priority.
Serial clauses are gated by the old Age, not traversed as a
list of actions during a single physical update. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

abbrev Local (S : Type) := S × S × S
abbrev Rule (S : Type) := Local S → S → S

inductive Direction
  | left | center | right
  deriving DecidableEq

variable {S A I : Type}

def cell (r : Local S) : Direction → S
  | .left => r.1
  | .center => r.2.1
  | .right => r.2.2

def offset : Direction → ℤ
  | .left => -1
  | .center => 0
  | .right => 1

/-- Notation 9.5, with body size B. Field selection on the
local triple is just the field of the indicated site. -/
theorem at_neighbor (ξ : Config ℤ S) (x : ℤ) (B : ℕ) (F : S → A) (j : Direction) :
    F (cell (ξ (x-B),ξ x,ξ (x+B)) j) = F (ξ (x+offset j*B)) := by
  cases j <;> simp [cell,offset,sub_eq_add_neg]

def perform (R : Rule S) : Transition S := fun r => R r r.2.1
def skip : Rule S := fun _ a => a
def update (put : S → A → S) (expression : Local S → A) : Rule S :=
  fun r acc => put acc (expression r)

def guard (C : Local S → Prop) (yes no : Rule S) : Rule S :=
  fun r => if C r then yes r else no r

def above (high low : Rule S) : Rule S := fun r acc => high r (low r acc)

def pfor (order : List I) (R : I → Rule S) : Rule S :=
  order.foldr (fun i rest => above (R i) rest) skip

def cfor (order : List I) (C : I → Local S → Prop) (R : I → Rule S) (fallback : Rule S) :
    Rule S := order.foldr (fun i rest => guard (C i) (R i) rest) fallback

def letValue (F : Local S → A) (R : A → Rule S) : Rule S := fun r => R (F r) r

/-- A priority chain of parallel writes associates without
changing the old state used by any expression. -/
theorem group (a b c : Rule S) : above (above a b) c = above a (above b c) := rfl

/-- When two parallel rules assign the same field, the higher
priority assignment wins, reading from the original row. -/
theorem priority (put : S → A → S)
    (replace : ∀ s a b, put (put s a) b = put s b) (f g : Local S → A) :
    above (update put f) (update put g) = update put f := by
  funext r acc
  exact replace acc _ _

/-- The pfor notation is simultaneous parallel composition
in the indicated priority order. -/
theorem pfor_cons (i : I) (xs : List I) (R : I → Rule S) :
    pfor (i :: xs) R = above (R i) (pfor xs R) := rfl

/-- The first true alternative wins in cfor, skipping all
later alternatives including the fallback. -/
theorem first_true (xs ys : List I) (i : I) (C : I → Local S → Prop) (R : I → Rule S)
    (fallback : Rule S) (r : Local S) (no : ∀ j ∈ xs, ¬C j r) (yes : C i r) :
    cfor (xs ++ i :: ys) C R fallback r = R i r := by
  induction xs with
  | nil => exact ite_eq_left yes
  | cons j xs ih =>
    change guard (C j) (R j) (cfor (xs ++ i :: ys) C R fallback) r = _
    rw [guard,ite_eq_right (no _ (List.mem_cons_self ..))]
    exact ih fun k l => no k (List.mem_cons_of_mem _ l)

/-- With no enabled clause, cfor falls through to the next
part of the enclosing conditional. -/
theorem none_true (xs : List I) (C : I → Local S → Prop) (R : I → Rule S)
    (fallback : Rule S) (r : Local S) (no : ∀ j ∈ xs, ¬C j r) :
    cfor xs C R fallback r = fallback r := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    change guard (C j) (R j) (cfor xs C R fallback) r = _
    rw [guard,ite_eq_right (no _ (List.mem_cons_self ..))]
    exact ih fun k l => no k (List.mem_cons_of_mem _ l)

variable (Age : S → ℕ) (t n : ℕ)

def during (R : Rule S) : Rule S :=
  guard (fun r => t ≤ Age r.2.1 ∧ Age r.2.1 < t+n) R skip

def series (m : ℕ) (R B : Rule S) := above (during Age t n R) (during Age (t+n) m B)

def successive (R : ℕ → Rule S) :=
  during Age t n (letValue (fun r => Age r.2.1 - t) R)

/-- Series composition selects only the first rule in its
initial n age units. -/
theorem series_left (m : ℕ) (R B : Rule S) (r : Local S)
    (l : t ≤ Age r.2.1) (u : Age r.2.1 < t+n) : series Age t n m R B r = R r := by
  funext acc
  simp [series,above,during,guard,l,u,u.not_ge,skip]

/-- In the following m age units only the second rule runs. -/
theorem series_right (m : ℕ) (R B : Rule S) (r : Local S)
    (l : t+n ≤ Age r.2.1) (u : Age r.2.1 < t+n+m) : series Age t n m R B r = B r := by
  funext acc
  simp [series,above,during,guard,l,u,l.not_gt,skip]

/-- An indexed loop with a one-step body executes its jth
body at age t+j. It does not duplicate n copies in the state. -/
theorem successive_at (R : ℕ → Rule S) (r : Local S) {j : ℕ} (l : j < n)
    (a : Age r.2.1 = t+j) : successive Age t n R r = R j r := by
  simp [successive,during,letValue,guard,a,l]

end
end Gacs.Paper.Nine
