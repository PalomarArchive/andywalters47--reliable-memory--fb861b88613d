module

public import Gacs.Paper.Frontier.WorkBandGate

/-! §19.5 → §20.2. The self text consults metadata from previous
calls at the same site. Keep every change to that site, with the
actual two ports and Rand chosen at each call. We need no common
calendar for different sites and no condition on earlier scratch. -/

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


def registeredAt (P : Tower) (n i : ℕ) (y : (P.floor n).S) :=
  (P.cell n y).2.kind = .member ∧ (P.cell n y).2.core.val.addr.val = i

def reading (P : Tower) (n : ℕ) (y : (P.floor n).S) :=
  (P.cell n y).2.core.val.age.val

def threshold (s : Level) (r : Fin 3) := Wave.origin s r + Eval.unit s

structure Past (P : Tower) (n i : ℕ) (r : Fin 3) (y : (P.floor n).S) where
  row : ℕ → (P.floor n).S
  len : ℕ
  last : row len = y
  two : 2 ≤ len
  started : reading P n (row 1) + 1 = threshold (P.lev n) r
  later : ∀ k, 2 ≤ k → k < len →
    threshold (P.lev n) r ≤ reading P n (row k) ∧ reading P n (row k) ≤ resetAge (P.lev n) r
  member : ∀ k < len, registeredAt P n i (row k)
  call : ∀ k < len, ∃ q, q.center = row k ∧
    Ten.produced (P.floor n).L (P.floor n).Tr q (row (k+1))
  paid : reading P n y + 2 ≤ threshold (P.lev n) r + len

namespace Past
variable {x y z : (P.floor n).S}

def start (a : registeredAt P n i x) (b : registeredAt P n i y)
    (c : reading P n y + 1 = threshold (P.lev n) r)
    (d : reading P n z = threshold (P.lev n) r)
    (wx : ∃ q, q.center = x ∧ Ten.produced (P.floor n).L (P.floor n).Tr q y)
    (wy : ∃ q, q.center = y ∧ Ten.produced (P.floor n).L (P.floor n).Tr q z) :
    Past P n i r z where
  row k := if k = 0 then x else if k = 1 then y else z
  len := 2
  last := rfl
  two := le_rfl
  started := c
  later k h l := by omega
  member k h := by interval_cases k <;> first | exact a | exact b
  call k h := by interval_cases k <;> first | exact wx | exact wy
  paid := by rw [d]

def extend (a : Past P n i r x) (b : registeredAt P n i x)
    (range : threshold (P.lev n) r ≤ reading P n x ∧ reading P n x ≤ resetAge (P.lev n) r)
    (cost : reading P n y ≤ reading P n x + 1)
    (w : ∃ q, q.center = x ∧ Ten.produced (P.floor n).L (P.floor n).Tr q y) :
    Past P n i r y where
  row k := if k ≤ a.len then a.row k else y
  len := a.len + 1
  last := ite_eq_right (by omega)
  two := by have := a.two;omega
  started := by rw [ite_eq_left (by have := a.two;omega : 1 ≤ a.len)]; exact a.started
  later k h l := by
    rw [ite_eq_left (Nat.le_of_lt_succ l)]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · rw [a.last]; exact range
    exact a.later k h lt
  member k h := by
    rw [ite_eq_left (Nat.le_of_lt_succ h)]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|lt
    · rw [a.last]; exact b
    exact a.member _ lt
  call k h := by
    rw [ite_eq_left (Nat.le_of_lt_succ h)]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|lt
    · rw [a.last,ite_eq_right (Nat.not_succ_le_self _)]
      exact w
    rw [ite_eq_left (show k+1 ≤ a.len from lt)]
    exact a.call _ lt
  paid := by have := a.paid;omega

end Past

end
end Gacs.Paper.Frontier.WorkBand
