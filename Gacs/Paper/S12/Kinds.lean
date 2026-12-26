module

public import Gacs.Paper.S12.Timing
public import Gacs.Paper.S12.Delay
public import Mathlib.Tactic.DeriveFintype

/-! Definitions 12.1–12.5 and the address ranges as
specified on pp.114–115 and pp.133–134. The two-color
case is variant 1 of Definition 13.4. False directions
mean left. These are fields of the local rule. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Gacs.Strong (Word)

inductive Kind
  | vac | latent | germ | channel (j : Bool) | growth (j : Bool) | member
  deriving DecidableEq, Fintype

def Kind.strength : Kind → ℕ
  | .vac => 0
  | .latent => 1
  | .germ => 2
  | .channel false => 3
  | .channel true => 4
  | .growth false => 5
  | .growth true => 6
  | .member => 7

def Kind.extension (k : Kind) (j : Bool) := k = .channel j ∨ k = .growth j
def Kind.live (k : Kind) := k ≠ .vac ∧ k ≠ .latent

/-- The rank order in (12.1) distinguishes all cell kinds,
with live kinds exactly those above latent. -/
theorem ranking : Function.Injective Kind.strength ∧
    ∀ k : Kind, k.live ↔ Kind.latent.strength < k.strength := by
  constructor
  · intro k m
    cases k <;> cases m <;> simp only [Kind.strength] <;>
      (repeat' first | split | (rename_i j; cases j))
    all_goals simp_all
  · intro k
    cases k with
    | channel j | growth j => cases j <;> simp [Kind.live,Kind.strength]
    | _ => simp [Kind.live,Kind.strength]

variable (s : Level)

structure Info where
  payload : Word (Eleven.pay s.plan s.n)
  plRedun : Word (Eleven.reserveBits s.plan s.n)
  util : Word (Eleven.reserveBits s.plan s.n)
  deriving Fintype

abbrev Address := ↥(Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)))
abbrev Age := Fin s.U

structure Head where
  kind : Kind
  addr : Address s
  age : Age s
  color : Bool
  doomed : Bool
  deriving DecidableEq, Fintype

def adj {S : Type} (u : Ten.Input S) (j : Bool) := u.adjacent j

def leftward (j : Bool) := j = false
def sign (j : Bool) : ℤ := if j then 1 else -1
def endAddr (j : Bool) : ℤ := if j then (s.Q:ℤ)-1 else 0
def germEnd (j : Bool) : ℤ := if j then 3*(s.Q:ℤ)-1 else -2*(s.Q:ℤ)
def center : ℤ := (s.Q:ℤ)/2

def usual (i : ℤ) := -(s.Q:ℤ) ≤ i ∧ i < 2*s.Q
def innerAddr (i : ℤ) := 0 ≤ i ∧ i < s.Q
def arm (j : Bool) (i : ℤ) := if j then (s.Q:ℤ) ≤ i else i < 0

variable {s}

def legal (x : Head s) : Prop :=
  match x.kind with
  | .vac | .latent | .germ => True
  | .member => innerAddr s x.addr
  | .growth j => usual s x.addr ∧ arm s j x.addr
  | .channel j => usual s x.addr ∧ arm s j x.addr ∧
      -(s.Q:ℤ)+1 ≤ (x.addr:ℤ) ∧ (x.addr:ℤ) ≤ 2*s.Q-2

def die (x : Head s) : Head s := { x with kind := .latent }
def erase (x : Head s) : Head s := { x with kind := .vac }

/-- Killing leaves the cell latent and preserves its
color. Erasing removes it. These are different updates. -/
theorem death (x : Head s) : (die x).kind = .latent ∧
    (die x).color = x.color ∧ (erase x).kind = .vac ∧ die x ≠ erase x :=
  ⟨rfl,rfl,rfl,fun h => Kind.noConfusion (congrArg Head.kind h)⟩

/-- The only allowed new occupied kind out of a
vacant state in D12.5 is latent. -/
theorem newborn_kind {A D : Type} {L : Ten.Alphabet A D} {T : Ten.Input A → D}
    (kind : A → Kind) (vac : ∀ x, ¬L.present x ↔ kind x = .vac)
    (latent : ∀ x ∈ L.latent, kind x = .latent)
    (r : Ten.Rules L T) {u : Ten.Input A} {v : A}
    (legalStep : Ten.produced L T u v) (empty : kind u.center = .vac) (born : L.present v) :
    kind v = .latent :=
  latent v (r.latentBirth u v legalStep ((vac _).mpr empty) born)

end
end Gacs.Paper.Twelve
