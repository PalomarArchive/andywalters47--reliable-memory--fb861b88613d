module

public import Gacs.Paper.Uniform.LiveCallerPort

/-! §§19.1,19.5,19.11. Every physical stripe coordinate chooses the proper destination, systematic or one of the eight checks. Its source and local pulse date follow from the literal row. -/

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

def row (s : Level) (j : Fin 3) := Header.atLevel s (Slot.vote j.val)
def slot (j : Fin 3) (b : Bool) := Slot.box (Slot.vote j.val) b
def input (b : Bool) := if b then Parity.result else Header.prepared
def edge (s : Level) (j : Fin 3) (i : ℕ) (b : Bool) := date (row s j) i b

def valid (s : Level) (i : ℕ) (b : Bool) :=
  i < s.Q ∧ (b = true → Header.position (54*s.P) (Height.checks s) i < 8)

theorem legal (ok : Height.Scale s.plan r) (g : Scalar.Symbols s) (k : Scalar.Bits s r) :
    valid s (Scalar.index s g.val k.val) (Scalar.rail s g) := by
  refine ⟨Scalar.inside ok g k,fun active => ?_⟩
  have l : Height.checks s ≤ g.val := le_of_not_gt (of_decide_eq_true active)
  let z : Check := ⟨g.val-Height.checks s,by have := g.isLt;omega⟩
  have q : Header.address (54*s.P) (Height.checks s) z k.val =
      Scalar.index s g.val k.val := by
    unfold Header.address Scalar.index
    rw [show Height.checks s+z.val=g.val from Nat.add_sub_of_le l]
  rw [← q,(Header.directs z (k.isLt.trans_eq (Height.width s ok))).1]
  exact z.isLt

theorem hasSlot (j : Fin 3) : Slot.vote j.val < 30 := by unfold Slot.vote;omega

theorem ownSlot (j : Fin 3) (b : Bool) :
    slot j b < 16 ∧ sharedSlot (slot j b) = false := by
  fin_cases j <;> cases b <;> decide

theorem inRange (b : Bool) : input b < Slot.boxes := by cases b <;> decide

theorem edgeInside (ok : Height.Scale s.plan r) (j : Fin 3) (v : valid s i b) :
    edge s j i b < fee s :=
  (budget (row s j) i b v.2).trans_le (Pulse.header ok (hasSlot j)).price

def request (w : Visit) (j : Fin 3) (t : ℕ) :=
  Need.mk w.s w.addr t .complement false (whole resultSlot) (whole (Slot.vote j.val))

theorem decode (w : Visit) (j : Fin 3) (t : ℕ) :
    draw (w.comp false resultSlot (Slot.vote j.val) t) =
      Syntax.execute (row w.s j) (Live.low (Slot.vote j.val)) t w.addr.toNat
        (Syntax.prepareNarrow (request w j t)) := by
  let u := request w j t
  have f : ¬ Syntax.preserve u := release u rfl (.inl (hasSlot j))
  have h : Syntax.header u := by left; rfl
  change (Recover.Receiver.program u).narrow = _
  rw [Recover.Receiver.off (show u.scope.number ≠ 7 from (by decide : (0:ℕ) ≠ 7)) (show ¬ Recover.Receiver.pending u from
    fun z => f (.inl z.2.1)) (by exact (by decide : (0:ℕ) ≠ 3)) (by exact (by decide : (0:ℕ) ≠ 4))]
  change Syntax.narrow u = _
  rw [Syntax.narrow,ite_eq_right f,ite_eq_left h]; rfl

end Last

end
end Gacs.Paper.Uniform.Live.Caller

