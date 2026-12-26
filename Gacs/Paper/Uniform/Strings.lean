module

public import Gacs.Paper.Uniform.Operands

/-! I → §9.14. Read a self-delimiting parameter from the actual
bit serialization. The forward loop consumes one continuation
bit and one data bit per entry. The second loop restores the
little-endian order, preserving leading and trailing zeroes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
variable {m n : ℕ} {p : Bits} {x : A} {y : B} {z : C} {b : Bool}
variable {f : Process B C}

def second (f : Process B C) (A : Type) [Layout A] : Process (A × B) (A × C) :=
  ((f.retain A).fromPort (A := A × B) (fun u : Col A × Col B => (u.2,u.1))).port (fun u => (u.2,u.1))

theorem Run.second (h : f.Run m p y n z b) (x : A) :
    (f.second A).Run m p (x,y) n (x,z) b := by
  have r : ((f.retain A).fromPort (A := A × B) (fun u : Col A × Col B =>
      (u.2,u.1))).Run m p (x,y) n (z,x) b := (h.retain x).fromPort _ (fun _ => rfl)
  exact r.port _ (fun _ => rfl)

def prepend (pair b : Bool) : Process ℕ ℕ :=
  if pair then ((push b).seq (push true)).seq (keep ℕ true) else
    (push b).seq (keep ℕ true)

def takeSecond (pair : Bool) : Process (ℕ × ℕ) (ℕ × ℕ) :=
  (pop.retain ℕ).branch ((prepend pair true).second ℕ) ((prepend pair false).second ℕ)

def entry (pair : Bool) :=
  (pop.retain ℕ).branch (takeSecond pair) (keep (ℕ × ℕ))

noncomputable section

def spelled (s : Bits) : Bits := writeMany Nine.bit s

@[simp] theorem spelled_nil : spelled [] = [false] := rfl
theorem spelled_cons (b : Bool) (s : Bits) :
    spelled (b::s) = true::b::spelled s := rfl

theorem spelled_length (s : Bits) : (spelled s).length = 2*s.length+1 := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [spelled_cons,List.length_cons,List.length_cons,List.length_cons,ih]; omega

def pack (pair : Bool) (s : Bits) := asNat (if pair then spelled s else s)

theorem add_bit (pair b : Bool) (s : Bits) :
    (prepend pair b).Run m p (pack pair s) 5 (pack pair (b::s)) true := by
  have a := push_run (p := p) (m := m) (pack pair s) b
  cases pair
  · have l := (a.seq (keeps _ true)).bound (show 1+1+1 ≤ 5 by decide)
    simpa only [pack,cons_value,prepend,Bool.false_eq_true,ite_false] using l
  have l := (a.seq (push_run _ true)).seq (keeps _ true)
  simpa only [pack,cons_value,spelled_cons,prepend,ite_true] using l

theorem take_run (pair b : Bool) (s acc : Bits) (e : (b::s).length ≤ m) :
    (takeSecond pair).Run m p (asNat (b::s),pack pair acc)
      7 (asNat s,pack pair (b::acc)) true := by
  have z := (next_bit (p := p) b s e).retain (pack pair acc)
  have u := (add_bit (m := m) (p := p) pair b acc).second (asNat s)
  cases b
  · exact z.no u _
  exact z.yes u _

/-- One common loop handles both collection and restoration.
As each pop removes a code bit, the remaining input still fits. -/
theorem entries (pair : Bool) (s tail acc : Bits) (e : (spelled s ++ tail).length ≤ m) :
    (entry pair).loop.Run m p (asNat (spelled s ++ tail),pack pair acc)
      (10*s.length+4) (asNat tail,pack pair (s.reverse ++ acc)) false := by
  induction s generalizing acc with
  | nil =>
    have z := (next_bit (p := p) false tail e).retain (pack pair acc)
    exact (z.no (keeps _ false) (takeSecond pair)).last
  | cons b s ih =>
    rw [spelled_cons,List.cons_append,List.cons_append] at e ⊢
    have t := (next_bit (p := p) true _ e).retain (pack pair acc)
    simp only [List.length_cons] at e
    have a := t.yes (take_run pair b (spelled s ++ tail) acc (by rw [List.length_cons]; omega)) (keep _)
    have j := a.more (ih (b::acc) (by omega))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 10*(s.length+1)+4 = 9+1+(10*s.length+4) by omega]
    exact j

/-- Start with the empty reversed code. Its numerical value is
zero even though the empty string has one delimiter. -/
def collect : Process ℕ (ℕ × ℕ) :=
  (entry true).loop.fromPort (fun r => (r,false))

theorem collect_run (s tail : Bits) (e : (spelled s ++ tail).length ≤ m) :
    collect.Run m p (asNat (spelled s ++ tail)) (10*s.length+4)
      (asNat tail,asNat (spelled s.reverse)) false := by
  have t := entries (p := p) true s tail [] e
  rw [List.append_nil] at t
  apply t.fromPort
  intro i
  have k : pack true [] = 0 := by decide
  rw [k]
  change (_,false) = (_,Nat.testBit 0 i)
  simp

def restore : Process ℕ ℕ :=
  ((entry false).loop.fromPort (A := ℕ) (fun r => (r,false))).port Prod.snd

theorem restore_run (s : Bits) (e : (spelled s).length ≤ m) :
    restore.Run m p (asNat (spelled s.reverse)) (10*s.length+4) (asNat s) false := by
  have t := entries (p := p) (m := m) false s.reverse [] []
    (by simpa only [List.append_nil,spelled_length,List.length_reverse] using
      (spelled_length s ▸ e : 2*s.length+1 ≤ m))
  rw [List.append_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at t
  apply Run.port (y := (asNat [],pack false s)) _ _ (fun _ => rfl)
  apply t.fromPort
  intro i
  have k : pack false [] = 0 := by decide
  rw [k]
  change (_,false) = (_,Nat.testBit 0 i)
  simp

def readString := collect.seq (restore.second ℕ)

/-- Exactly the named string value and the still unread suffix.
The same subroutine also reads binary literals in the template. -/
theorem read_string (s tail : Bits) (e : (spelled s ++ tail).length ≤ m) :
    readString.Run m p (asNat (spelled s ++ tail)) (20*s.length+9)
      (asNat tail,asNat s) false := by
  have k : (spelled s).length ≤ m := by rw [List.length_append] at e; omega
  exact ((collect_run s tail e).seq ((restore_run s k).second _)).bound (by omega)

end
end Gacs.Paper.Uniform.Process
