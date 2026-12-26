module

public import Gacs.Paper.Uniform.LiveAdjRead

/-! Positive gate specification for §§19.3 and 20.4. Read one actual
input at each source, at its scheduled call. Timestamps may differ.
Do not require a clean value at the original tap or an initialized
argument register. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RelayVote
open Twelve
variable {q i n t x a : ℕ} {τ : Type}

def left (q : ℕ) := q/4
def mid (q : ℕ) := (q+1)/2
def right (q : ℕ) := (3*q+3)/4
def here (i : ℕ) (b : Bool) := if b then i+1 else i-1
def hold (a : ℕ) := Act.copy (none,a)
def read (x : ℕ) (tag wire : ℕ → τ → Bool) (i : ℕ) (v : τ) (a : Ref) :=
  match a.1 with
  | none => if a.2 = x then tag i v else wire i v
  | some b => wire (here i b) v

/-- The last-write consequence of WorkBand.Loading.trace, restricted to
the adjacency job. A predecessor is an actual observation on a
neighbouring pitch at that same time, within one age. -/
structure Passage (q x a : ℕ) (τ : Type) where
  on : ℕ → ℕ → τ → Prop
  wire : ℕ → τ → Bool
  tag : ℕ → τ → Bool
  previous : ∀ {i n v}, i < q → on i n v → ∀ k, k < n → n ≤ 347*q →
    (∀ y, k < y → y ≤ n → gate q i y x a = hold a) →
    ∃ u, on i k u ∧
      (∀ b, (b = false → 0 < i) → here i b < q →
        ∃ z, on (here i b) z u ∧ k ≤ z+1 ∧ z ≤ k+1) ∧
      wire i v = actBit (read x tag wire i u) (wire i u) (gate q i k x a)

namespace Passage
variable (c : Passage q x a τ)

def Triple (b : Bool) : Prop :=
  ∃ l m r, c.on (left q) (q+2*left q) l ∧ c.on (mid q) (2*q+4) m ∧
    c.on (right q) (3*q-2*right q) r ∧
    b = majority (c.tag (left q) l) (c.tag (mid q) m) (c.tag (right q) r)

end Passage

/-- The actual value anywhere after both sweeps is a spatial majority
of three physical readings. A single interval shorter than the spacing
can spoil at most one input if all outside tags are intact. -/
def SpreadGoal : Prop :=
  ∀ {q x y : ℕ} {τ : Type}, 8 ≤ q → ∀ (a : Passage q x y τ)
    {i n v}, i < q → a.on i n v → 6*q < n → n ≤ 347*q →
      a.Triple (a.wire i v) ∧
      ∀ (b : Bool) (start len : ℕ), len ≤ q/4 →
        (∀ j k u, a.on j k u → (j < start ∨ start+len ≤ j) → a.tag j u = b) →
        a.wire i v = b

end Gacs.Paper.Uniform.Live.RelayVote
