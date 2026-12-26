module

public import Gacs.Paper.Uniform.LiveMailCycle

/-! §18.1–3. The sender and its forward receiving colony form a lane of 2Q sites. Coordinates reflect with direction. A token retains its posting time and bit. Its adjacency flag is set exactly on the second half. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


structure Token where
  home : ℤ
  time : ℕ
  bit : Bool
  deriving DecidableEq

abbrev Lane := ℤ → Option Token

def Pair (a b : Token) := a = b ∨ b.home = a.home+1

structure Scope (q i : ℤ) (a : Token) : Prop where
  start : 0 ≤ a.home
  stop : a.home < q
  passed : a.home ≤ i
  coming : i ≤ q+a.home

/-- The interior copy of a token is always backed by one of its two neighbors.
At a new posting, an unacknowledged origin may be isolated at the back. -/
structure Coherent (q : ℤ) (x : Lane) (e : ℤ → Prop) : Prop where
  span : ∀ {i a}, x i = some a → Scope q i a
  order : ∀ {i a b}, x i = some a → x (i+1) = some b → Pair a b
  whole : ∀ {i a}, x i = some a → i+1 < q → x (i+1) ≠ none
  backed : ∀ {i a}, x i = some a → i < q+a.home → x (i+1) ≠ some a →
    x (i-1) = none ∧ i = a.home ∨ x (i-1) = some a
  active : ∀ {i b}, e i → x (i+1) = some b → b.home = i+1 →
    x (i+1+1) = some b → x i ≠ none

def signal (q i : ℤ) (x : Lane) :=
  (i+1 = q ∧ x (i-1) = none ∧
    (x (i+1) = none ∨ ∃ p, x (i+1) = some p ∧ p.home = 0)) ∨
    ∃ p, x (i+1) = some p ∧ p.home = i+1

structure New (q i : ℤ) (x : Lane) (e : ℤ → Prop) (a : Token) : Prop where
  clear : x i = none
  origin : a.home = i
  start : 0 ≤ i
  stop : i < q
  openAt : e i
  fired : signal q i x

def Cause (q i : ℤ) (x : Lane) (e : ℤ → Prop) (a : Token) :=
  (x (i-1) = some a ∧ i ≤ q+a.home) ∨
  New q i x e a ∨
  (x i = some a ∧ ((i = a.home ∧ x (i+1) ≠ some a) ∨
    (i+1 = q ∧ e i ∧ x (i-1) = none ∧ x (i+1) = some a))) ∨
  (x i = some a ∧ i = q+a.home ∧ x (i-1) ≠ none)

structure Pass (q : ℤ) (x y : Lane) (e : ℤ → Prop) : Prop where
  move : ∀ {i a}, x i = some a → i < q+a.home → y (i+1) = some a
  hold : ∀ {i a}, x i = some a → i < q+a.home → x (i+1) ≠ some a → y i = some a
  causes : ∀ {i a}, y i = some a → Cause q i x e a
  post : ∀ {i a}, 0 ≤ i → i+1 < q → e i → x i = none →
    x (i+1) = some a → a.home = i+1 → y i ≠ none

variable {q i : ℤ} {x y : Lane} {a b c : Token} {e e' : ℤ → Prop}

theorem Scope.range (h : Scope q i a) : 0 ≤ i ∧ i < 2*q := by
  cases h;omega

theorem cold (q : ℤ) (e : ℤ → Prop) : Coherent q (fun _ => none) e := by
  constructor <;> intros <;> contradiction

theorem Coherent.outside (h : Coherent q x e) (off : i < 0 ∨ 2*q ≤ i) :
    x i = none := by
  cases a : x i with
  | none => rfl
  | some b => have := (h.span a).range;omega

theorem Coherent.behind (h : Coherent q x e) (p : x i = some a)
    (l : x (i-1) = some b) : Pair b a :=
  h.order l (by simpa only [sub_add_cancel] using p)

theorem Pair.le (l : Pair a b) : a.home ≤ b.home := by
  rcases l with e|e
  · rw [e]
  omega


end
end Gacs.Paper.Uniform.Live.Mail.Drain



