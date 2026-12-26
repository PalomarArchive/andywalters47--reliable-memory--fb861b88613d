module

public import Gacs.Paper.Uniform.LiveRecoverTile

/-! §19.5. A complete checked range test in one instruction window, plus the preservation of every unallocated work bit. Source is register 96 on the narrow band. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

def held (x : Trace) (t : ℕ) : Line := fun i => x t i rawSlot

theorem partSafe (p : Plays H x t (checkTime H) (pulse H s n b k r))
    (e : i < H) (safe : ExternalBit j) (off : j ≠ k) :
    x (t+checkTime H) i j = x t i j := by
  have a := safe.1
  unfold result save at a
  have h : External j := ⟨by unfold carrier result;omega,safe.2⟩
  rw [checkTime,← Nat.add_assoc]
  refine Eq.trans ?_ (private_slot (leading p) e h)
  apply (trailing p).unchanged safe.2 e
  intro z _
  unfold bitJob cycle
  split_ifs <;> apply other <;>
    first | exact off | (simp only [save,ceiling,inverseSlot];omega)

theorem groupSafe (p : Plays H x t ((H+1)*checkTime H) (gathered H s n b k))
    (e : i < H) (safe : ExternalBit j) (off : j ≠ k) :
    x (t+(H+1)*checkTime H) i j = x t i j := by
  suffices ∀ r ≤ H+1, x (instant t (checkTime H) r) i j = x t i j from this _ le_rfl
  intro r h
  induction r with
  | zero => simp [instant]
  | succ r ih =>
    rw [plusOne,partSafe (part p h) e safe off]
    exact ih (by omega)

theorem beginBit (p : Plays H x t (duration H) (check H s n b k))
    (e : i < H) (small : j < Slot.boxes) :
    x (t+1) i j = if j = k then false else x t i j := by
  rw [p 0 (positive H) i e j small]
  by_cases l : j = k
  · subst j; simp [check,written,actBit]
  simp [check,other _ l,actBit,l]

theorem queue (p : Plays H x t (duration H) (check H s n b k)) :
    Plays H x (t+1) ((H+1)*checkTime H) (gathered H s n b k) := by
  apply p.block (u:=1) le_rfl
  intro z _
  rw [check,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem checkSafe (p : Plays H x t (duration H) (check H s n b k))
    (e : i < H) (safe : ExternalBit j) (off : j ≠ k) :
    x (t+duration H) i j = x t i j := by
  rw [duration,← Nat.add_assoc,groupSafe (queue p) e safe off,
    beginBit p e safe.2,ite_eq_right off]

theorem checkPass (p : Plays H x t (duration H) (check H s n b k))
    (e : i < H) (dest : onStack k) (inside : s+n ≤ H) (limit : b ≤ 2^n) :
    x (t+duration H) i k = Gate.apply (held x t) (.upper s n b) := by
  have a := dest.1
  have init : x (t+1) i k = false := by rw [beginBit p e dest.2,ite_eq_left rfl]
  have g : extract (held x (t+1)) s n = extract (held x t) s n := by
    funext l
    rw [extract,extract,held,held,beginBit p (by omega : s+l.val < H)
      (by decide : rawSlot < Slot.boxes),ite_eq_right (by unfold rawSlot;omega)]
  rw [duration,← Nat.add_assoc,computed (queue p) dest inside limit e init]
  change decide (amount (held x (t+1)) s n < b) = _
  unfold amount
  rw [g]
  rfl

end Gacs.Paper.Uniform.Live.Recover.Test

