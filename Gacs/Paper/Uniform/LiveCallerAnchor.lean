module

public import Gacs.Paper.Uniform.LiveCallerBox

/-! §19.11. Select the actual vote pass by quotient and remainder. Its pending narrow command at the pulse reads the addressed source, and the rest of this encoding keeps the output bit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}
namespace Last
variable {i : ℕ} {j : Fin 3} {b : Bool}

def within (w : Visit) (j : Fin 3) (t : ℕ) :=
  j.val*w.passCost + afterRead w + t

theorem finish (w : Visit) (j : Fin 3) :
    within w j w.code = (j.val+1)*w.passCost := by
  unfold within
  rw [Nat.succ_mul,Nat.add_assoc,← ReadBack.priced]

variable {width aux : ℕ} (c : Command w.s width aux)

theorem replay (j : Fin 3) (h : t < w.code) :
    w.after c (within w j t) = w.comp false resultSlot (Slot.vote j.val) t := by
  have n : afterRead w + t < w.passCost := by rw [ReadBack.priced]; omega
  have stop : within w j t < 3*w.passCost := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ j.isLt)
    rw [← finish];unfold within;omega
  have pos := ReadBack.positive w
  have div : within w j t / w.passCost = j.val :=
    Nat.div_eq_of_lt_le (by unfold within; omega) (by rw [Nat.succ_mul];unfold within;omega)
  have rem : within w j t % w.passCost = afterRead w+t := by
    rw [within,Nat.add_assoc,Nat.mul_comm j.val,Nat.mul_add_mod,Nat.mod_eq_of_lt n]
  rw [Visit.after,ite_eq_left stop,div,rem,atMark]

def pulse (w : Visit) (j : Fin 3) (b : Bool) := edge w.s j w.addr.toNat b

theorem fires (j : Fin 3) (v : valid w.s w.addr.toNat b) :
    driver (w.comp false resultSlot (Slot.vote j.val) (pulse w j b)) (slot j b)
      (.copy (none,input b)) := by
  have slotEq : slot j b = sink (row w.s j) (Live.low (Slot.vote j.val)) b := by
    cases b <;> rfl
  unfold driver
  rw [decode,pulse,edge,exactTick _ _ _ _ _ v.2,slotEq]
  exact ⟨rfl,written _⟩

theorem finished (j : Fin 3) (v : valid w.s w.addr.toNat b)
    (ok : Height.Scale w.s.plan r) (past : pulse w j b < t) :
    driver (w.comp false resultSlot (Slot.vote j.val) t) (slot j b) .keep := by
  have slotEq : slot j b = sink (row w.s j) (Live.low (Slot.vote j.val)) b := by
    cases b <;> rfl
  unfold driver
  rw [decode,slotEq]
  exact (afterTick _ _ _ _ _ (Pulse.header ok (hasSlot j)).toDedicated v.1 past).2

end Last

end
end Gacs.Paper.Uniform.Live.Caller

