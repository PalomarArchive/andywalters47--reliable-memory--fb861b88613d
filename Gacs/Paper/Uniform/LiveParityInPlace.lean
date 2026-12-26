module

public import Gacs.Paper.Uniform.LiveParityActual
public import Gacs.Paper.Uniform.LiveRibbonRounds

/-! §19.11. On every actual packet, both the refresh
and the three-packet update write the coded low and high
window selected by the address. All three independently
scheduled checks are included. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {k i t r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

open Systematic.Repair Desk.Wave.LocalCopy
variable {root : Turn.seat s.next x = 0}

def produced (v : Literal p m) (D : Seed s) (x : ℤ) (ok : Height.Scale s.plan r)
    (A src dst start stop : ℕ) :=
  packet (Height.staging s.next A src dst) (Height.degree s.next r)
      (Pulse.atAge s.next (board v D x)) stop =
    (Stripes.code (Height.degree s.next r)
      (Stripes.payloadPlace (Height.long s.next ok) (Seed.width s))
      (Height.room s.next ok)).encode
      (Layout.dataWord (Height.degree s.next r) (Pulse.atAge s.next (board v D x))
        A (Height.half s.next) start (Live.low src) (Height.long s.next ok))

theorem encode_slice (w : Visit) (u : Bool) (j t : ℕ) :
    w.slice u j (writeAt w u+t) =
      w.payload false (.bank (scratch u) (firstSlot w.s u))
        (.bank (Slot.check j) (firstSlot w.s u)) t := by
  cases u <;> simp only [Visit.slice,writeAt,scratch,firstSlot,Bool.false_eq_true,
      ite_false,ite_true,whole,Nat.add_assoc,Nat.add_sub_cancel_left,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  split
  · omega
  rfl

variable (h : Colonies v D) (reads : TwoReads v D root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include h reads md setup cap ok codec

theorem every (q : Piece s.next) (j : Fin 3) :
    let w := bench p s
    let u := updateMode y
    let start := votes w (reserveAt s p q.val) j.val u
    produced v D x ok (firstSlot s.next u) (scratch u) (Slot.check j.val)
      (start+writeAt w u) (start+w.runSlice u) := by
  intro w u start
  have run := passAt (Systematic.Repair.work reads.cost q.isLt) j j.isLt
  have eq : w.runSlice u = writeAt w u + 2*fee s.next := by
    rw [total];unfold w bench visitAt;rw [setup];rfl
  rw [eq,← Nat.add_assoc]
  have a : firstSlot s.next u ≤ 2*Live.span s.next := by unfold firstSlot;split <;> omega
  have c : scratch u < 30 := by cases u <;> decide
  have l : Slot.check j.val < 30 := by unfold Slot.check;omega
  have d : scratch u ≠ Slot.check j.val := by
    unfold scratch Slot.plUpdate Slot.decoded Slot.check
    split <;> omega
  exact codeword (A:=firstSlot s.next u) (src:=scratch u) (dst:=Slot.check j) h reads md setup run eq.ge
    (fun i z _ => encode_slice (visitAt p s i) u j z) cap ok codec a c l d


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

