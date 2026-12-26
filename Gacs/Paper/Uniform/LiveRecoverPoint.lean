module

public import Gacs.Paper.Uniform.LiveRecoverCertify

/-! §19.5. The short terminal rewrite at one pitch is a straight sequence of old-source bit operations. Its register map is bounded by the actual box count. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

namespace Point

abbrev Addr := Fin Slot.boxes
abbrev Memory := Addr → Bool

inductive Operand
  | fill (b : Bool)
  | read (a : Addr)
  | xor (a b : Addr)
  | and (a b : Addr)

def Operand.lower : Operand → Act
  | .fill b => .fill b
  | .read a => .copy (none,a.val)
  | .xor a b => .xor (none,a.val) (none,b.val)
  | .and a b => .and (none,a.val) (none,b.val)

def Operand.value (x : Memory) : Operand → Bool
  | .fill b => b
  | .read a => x a
  | .xor a b => x a ^^ x b
  | .and a b => x a && x b

abbrev Code := List (Addr × Operand)

def issue (c : Code) (z : ℕ) : Orders :=
  match c[z]? with
  | none => {}
  | some (d,o) => write d.val o.lower

def evaluate (m : Memory) (v : Addr × Operand) : Memory :=
  fun k => if k.val = v.1.val then v.2.value m else m k

def view (v : Thread) : Memory := fun i => v i.val

theorem run (c : Code)
    (p : ∀ z < c.length, ∀ k < Slot.boxes,
      x (t+z+1) i k = actBit (source (x (t+z)) i) (x (t+z) i k) ((issue c z).action k)) :
    view (x (t+c.length) i) = c.foldl evaluate (view (x t i)) := by
  induction c generalizing t with
  | nil => rfl
  | cons v c ih =>
    have first : view (x (t+1) i) = evaluate (view (x t i)) v := by
      funext k
      have a := p 0 (by simp) k.val k.isLt
      change x (t+1) i k.val = actBit _ _ ((write v.1.val v.2.lower).action k.val) at a
      change x (t+1) i k.val = if k.val = v.1.val then _ else _
      rw [a]
      split
      next h =>
        rw [h,written]
        cases v with | mk d o => cases o <;> rfl
      next h => rw [other _ h];rfl
    rw [List.length_cons,Nat.add_comm c.length 1,← Nat.add_assoc,List.foldl_cons,← first]
    apply ih
    intro z hz k hk
    rw [Nat.add_assoc t 1 z,Nat.add_comm 1 z]
    exact p (z+1) (by simpa using hz) k hk

def program (c : ℕ → Code) : Job := fun z i => issue (c i) z

theorem executes {c : ℕ → Code} (p : Plays H x t n (program c)) (e : i < H)
    (h : (c i).length = n) :
    view (x (t+n) i) = (c i).foldl evaluate (view (x t i)) := by
  subst n
  exact run _ fun z hz k hk => p z hz i e k hk

end Point

end Gacs.Paper.Uniform.Live.Recover.Test

