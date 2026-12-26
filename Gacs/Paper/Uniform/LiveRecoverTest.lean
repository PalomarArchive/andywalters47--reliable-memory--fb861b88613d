module

public import Gacs.Paper.Uniform.LiveRecoverRecord

/-! §19.5. Field-bound tests usable by a serial validator. Every atomic test reads a contiguous piece with little-endian upper bound. It does not branch on the old letter while choosing a query. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

abbrev Line := ℕ → Bool
def extract (w : Line) (i n : ℕ) : Word n := fun j => w (i+j.val)
def amount (w : Line) (i n : ℕ) := Nat.ofBits (extract w i n)

inductive Gate where
  | top
  | upper (start size limit : ℕ)
  | invert (g : Gate)
  | fork (either : Bool) (a b : Gate)

namespace Gate
def both := Gate.fork false
def any := Gate.fork true
def apply (w : Line) : Gate → Bool
  | .top => true
  | .upper i n m => decide (amount w i n < m)
  | .invert g => !(apply w g)
  | .fork flag a b => if flag then apply w a || apply w b else apply w a && apply w b

def fits (N : ℕ) : Gate → Prop
  | .top => True
  | .upper i n m => i+n ≤ N ∧ m ≤ 2^n
  | .invert g => fits N g
  | .fork _ a b => fits N a ∧ fits N b

variable (w : Line) (i n m : ℕ) (x y : Gate)
@[simp] theorem both_ok :
    apply w (both x y) = true ↔ apply w x = true ∧ apply w y = true := by simp [both,apply]
@[simp] theorem any_ok :
    apply w (any x y) = true ↔ apply w x = true ∨ apply w y = true := by simp [any,apply]
@[simp] theorem invert_ok :
    apply w (.invert x) = true ↔ ¬apply w x = true := by simp [apply]
@[simp] theorem upper_ok :
    apply w (.upper i n m) = true ↔ amount w i n < m := decide_eq_true_iff
end Gate

variable {A B : Type} {a : Format A} {b : Format B}

structure Schema (a : Format A) where
  check : ℕ → Gate
  legal : ∀ w start, Gate.apply w (check start) = true ↔
      ∃ v, a.put v = extract w start a.width
  compact : ∀ start N, start + a.width ≤ N → Gate.fits N (check start)

theorem slices (w : Line) (start m n : ℕ) :
    extract w start (m+n) = Fin.append (extract w start m) (extract w (start+m) n) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  rw [Fin.append_right]
  simp only [extract,Fin.val_natAdd,Nat.add_assoc]

def seq (p : Schema a) (q : Schema b) : Schema (pair a b) where
  check i := .both (p.check i) (q.check (i+a.width))
  compact i N k := by
    change i+(a.width+b.width) ≤ N at k
    exact ⟨p.compact i N (by omega),q.compact _ N (by omega)⟩
  legal w i := by
    rw [Gate.both_ok,p.legal,q.legal]
    change _ ↔ ∃ v : A × B,
      Fin.append (a.put v.1) (b.put v.2) = extract w i (a.width+b.width)
    rw [slices]
    constructor
    · rintro ⟨⟨u,hu⟩,v,hv⟩
      exact ⟨(u,v),congrArg₂ Fin.append hu hv⟩
    rintro ⟨⟨u,v⟩,h⟩
    constructor
    · refine ⟨u,funext fun j => ?_⟩
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd b.width j)
    refine ⟨v,funext fun j => ?_⟩
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd a.width j)

def rename {f : B → A} {e : Function.Injective f} (q : Schema a)
    (u : Function.Surjective f) : Schema (via a f e) where
  check := q.check
  compact := q.compact
  legal w i := by
    rw [q.legal]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨y,rfl⟩ := u x
      exact ⟨y,h⟩
    rintro ⟨y,h⟩
    exact ⟨f y,h⟩

end Gacs.Paper.Uniform.Live.Recover.Test

