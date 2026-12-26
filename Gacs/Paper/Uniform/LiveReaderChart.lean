module

public import Gacs.Paper.Uniform.LiveReaderFront

/-! §19.5. A fixed validation program can vary the positions and bounds of its comparisons with the level. Every such variation is represented by a charged term. The instruction count and destinations stay fixed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Test

inductive Entry (m : ℕ) : (Sample → Option Tile) → Type where
  | empty : Entry m (fun _ => none)
  | fixed (k : ℕ) (f : Small) : Entry m (fun _ => some (.op k f))
  | compare {S N B : Sample → ℕ} (k : ℕ) (s : Form m 60 S) (n : Form m 60 N)
      (b : Form m 60 B) : Entry m (fun t => some (.test k (S t) (N t) (B t)))

structure Deck (m : ℕ) (v : Sample → List Tile) where
  size : ℕ
  length : ∀ t, (v t).length = size
  lookup : ∀ i : ℕ, Entry m (fun t => (v t)[i]?)

namespace Deck
variable {a b : Sample → List Tile} {y : Sample → Tile}

def one (v : Entry m (fun t => some (y t))) : Deck m (fun t => [y t]) where
  size := 1
  length _ := rfl
  lookup
    | 0 => v
    | _+1 => .empty

def append (p : Deck m a) (q : Deck m b) : Deck m (fun t => a t ++ b t) where
  size := p.size+q.size
  length t := by rw [List.length_append,p.length,q.length]
  lookup i := by
    by_cases left : i < p.size
    · have e : (fun t => (a t ++ b t)[i]?) = (fun t => (a t)[i]?) := by
        funext t
        exact List.getElem?_append_left (by rw [p.length];exact left)
      rw [e]
      exact p.lookup i
    have e : (fun t => (a t ++ b t)[i]?) = (fun t => (b t)[i - p.size]?) := by
      funext t
      rw [List.getElem?_append_right (by rw [p.length];omega),p.length]
    rw [e]
    exact q.lookup _
end Deck

abbrev Chart (m : ℕ) (g : Sample → Gate) :=
  ∀ k, Deck m (fun t => Gate.emit k (g t))

namespace Chart
variable {p q : Sample → Gate}

def top : Chart m (fun _ => .top) := fun k => Deck.one (.fixed k .yes)

def limit (s : Form m 60 A) (n : Form m 60 N) (b : Form m 60 Y) :
    Chart m (fun t => .upper (A t) (N t) (Y t)) :=
  fun k => Deck.one (.compare k s n b)

def flip (a : Chart m p) : Chart m (fun t => .invert (p t)) :=
  fun k => (a k).append (Deck.one (.fixed k .neg))

def pair (flag : Bool) (a : Chart m p) (b : Chart m q) :
    Chart m (fun t => .fork flag (p t) (q t)) :=
  fun k => ((b k).append (a (k+1))).append (Deck.one (.fixed k (.pair flag)))

end Chart

end
end Gacs.Paper.Uniform.Live.Recover.Script

