module

public import Gacs.Paper.Uniform.LiveRecoverCompare
public import Gacs.Paper.Uniform.LiveRecoverAlbum

/-! §19.5. A reset-and-compare instruction and two-register Boolean operations. The accumulator is only overwritten after the temporary result is stable. No arithmetic operation reads the cell it is currently writing. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

inductive Small where
  | yes
  | neg
  | pair (either : Bool)
  deriving Inhabited

def Small.out (a : Bool) (u v : Bool) := if a then u || v else u && v

def Small.value (u v : Bool) : Small → Bool
  | .yes => true
  | .neg => !u
  | .pair b => out b u v

def Small.control : Small → Bool
  | .pair b => b
  | _ => true

def Small.act (k : ℕ) : Small → Act
  | .yes => .fill true
  | .neg => .xor (none,k) (none,save)
  | .pair _ => .vote (none,k) (none,k+1) (none,save)

def logic (k : ℕ) (f : Small) : Job := fun q _ =>
  if q = 0 then write save (.fill f.control)
  else if q = 1 then write ceiling (f.act k)
  else write k (.copy (none,ceiling))

/-- The remaining time, for a short operation, repeats a copy from
a frozen bank. No old result is read twice as a new operand. -/
def duration (H : ℕ) := 1 + (H+1)*checkTime H

theorem minimum (H : ℕ) : 3 ≤ duration H := by
  rw [duration,Nat.succ_mul,checkTime]
  omega

theorem positive (H : ℕ) : 0 < duration H := lt_of_lt_of_le (by decide) (minimum H)

def check (H s n b k : ℕ) : Job := fun t =>
  if t=0 then fun _ => write k (.fill false)
  else gathered H s n b k (t-1)

inductive Tile where
  | test (k s n b : ℕ)
  | op (k : ℕ) (f : Small)

def issue (H : ℕ) : Tile → Job
  | .test k s n b => check H s n b k
  | .op k f => logic k f

def reads (H : ℕ) (x : Parity.Trace) (t : ℕ) (code : List Tile) :=
  Album.Reads H x t (duration H) (issue H) code

def ExternalBit (k : ℕ) := (k < save ∨ result < k) ∧ k < Slot.boxes
variable (dest : onStack k) (e : i < H)

theorem logicSafe {f : Small} (p : Plays H x t (duration H) (logic k f))
    (d : i < H) (out : ExternalBit j) (ne : j ≠ k) :
    x (t+duration H) i j = x t i j := by
  apply p.unchanged out.2 d
  intro u _
  have o := out.1
  unfold result save at o
  unfold logic
  split_ifs <;> apply other <;> first | exact ne | (simp only [save,ceiling];omega)

theorem readOp (f : Small) (y : Plane) (u : Bool) (h : y i save = f.control) :
    actBit (Parity.source y i) u (f.act k) = f.value (y i k) (y i (k+1)) := by
  cases f with
  | yes => rfl
  | neg => simp [Small.act,Small.value,actBit,source,h,Small.control]
  | pair v =>
    simp only [Small.act,Small.value,actBit,source,h,Small.control]
    cases y i k <;> cases y i (k+1) <;> cases v <;> rfl

include dest e

theorem writtenOp {f : Small} (p : Plays H x t (duration H) (logic k f))
    (room : k+1 < Slot.boxes) :
    x (t+duration H) i k = f.value (x t i k) (x t i (k+1)) := by
  have a := minimum H
  have h : x (t+1) i save = f.control := by
    rw [p 0 (by omega) i e save (by decide)]
    simp [logic,written,actBit]
  have old (j : ℕ) (l : 112 ≤ j) (u : j < Slot.boxes) : x (t+1) i j = x t i j := by
    rw [p 0 (by omega) i e j u]
    simp [logic,other _ (by unfold save;omega : j ≠ save),actBit]
  have tmp : x (t+2) i ceiling = f.value (x t i k) (x t i (k+1)) := by
    rw [p 1 (by omega) i e ceiling (by decide)]
    simp [logic,written,readOp _ _ _ h,old k dest.1 dest.2,old (k+1) (by have := dest.1;omega) room]
  have endAt : ∀ z, 2 ≤ z → z ≤ duration H →
      x (t+z) i ceiling = x (t+2) i ceiling := by
    intro z lower
    induction z,lower using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ z zz ih =>
      intro lim
      rw [← Nat.add_assoc,p z lim i e ceiling (by decide)]
      rw [logic,ite_eq_right (by omega),ite_eq_right (by omega),
        other _ (by unfold ceiling;have := dest.1;omega),actBit,ih (by omega)]
  have num : t+duration H = t+(duration H-1)+1 := by omega
  rw [num,p (duration H-1) (by omega) i e k dest.2,logic,ite_eq_right (by omega),
      ite_eq_right (by omega),written,actBit,source,endAt _ (by omega) (by omega),tmp]

end Gacs.Paper.Uniform.Live.Recover.Test

