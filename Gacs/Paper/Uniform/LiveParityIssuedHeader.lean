module

public import Gacs.Paper.Uniform.LiveParityIngress
public import Gacs.Paper.Uniform.LiveParityReturning

/-! §19.11. At each of the actual three Process
passes the candidate in the voting bank is completely
re-encoded, from the very last version of the new logical
drawers and the scalar result. -/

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

open Systematic.Repair Systematic.ReadBack
variable {root : Turn.seat s.next x = 0}
    (h : Colonies v D) (reads : TwoReads v D root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)

/-- At the encode ages of pass `r` the protected arm issues the encode row itself. -/
theorem encodeAt (L : ℕ) (codec : Need → Rows) (w : Visit) {r z : ℕ} (hr : r < 3)
    (hz : z < w.code) :
    Protection.branch L codec w (r*w.passCost+(Protection.afterRead w+z)) =
      (codec ⟨w.s,w.addr,z,.complement,false,whole resultSlot,whole (Slot.vote r)⟩).narrow := by
  have pc : w.passCost = Protection.afterRead w + w.code := by
    unfold Visit.passCost Protection.afterRead Protection.startArgs;omega
  have a := Nat.mul_le_mul_right w.passCost (show r+1 ≤ 3 from hr)
  rw [Nat.succ_mul] at a
  have pos : 0 < w.passCost := by omega
  have div : (r*w.passCost+(Protection.afterRead w+z))/w.passCost = r := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have rem : (r*w.passCost+(Protection.afterRead w+z))%w.passCost =
      Protection.afterRead w+z := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have h1 : ¬Protection.afterRead w+z < w.gap := by
    unfold Protection.afterRead Protection.startArgs;omega
  have h2 : ¬Protection.afterRead w+z < Protection.startArgs w := by
    unfold Protection.afterRead;omega
  have h3 : ¬Protection.afterRead w+z < Protection.readStart w := by
    unfold Protection.readStart Protection.afterRead;omega
  have h4 : ¬Protection.afterRead w+z < Protection.gateStart w := by
    unfold Protection.gateStart Protection.readStart Protection.afterRead;omega
  have h5 : ¬Protection.afterRead w+z < Protection.afterRead w := by omega
  rw [Protection.branch,ite_eq_left (show r*w.passCost+(Protection.afterRead w+z) <
      3*w.passCost by omega),Protection.pass,div,rem,Protection.passWire,ite_eq_right h1,
    ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,Nat.add_sub_cancel_left]

include h reads md setup ok codec
/-- The encode request of pass `j` lies inside the protection window, where the arm issues the same narrow row. -/
theorem put (j : Fin 3) :
    callsAt v D x (stageAt s p j.val + afterRead (bench p s))
      (head s.next .complement (whole resultSlot) (Slot.vote j.val)) := by
  have z := paid reads.cost j.isLt
  have size : afterRead (bench p s) + fee s.next ≤ (bench p s).passCost := by
    rw [priced];unfold bench visitAt;rw [setup];exact le_rfl
  refine onSpan h reads md z _ size ?_ ?_
  · intro i t _
    exact atMark (visitAt p s i) (targetOrder v y) j t
  intro i b t lo hi last cl B np
  let w := visitAt p s i
  have addr : Wave.inside s.next i := ⟨by omega,by omega⟩
  have fe : fee s.next = w.code := by unfold w visitAt;rw [setup];rfl
  have pc : w.passCost = afterRead (bench p s) + w.code := priced w
  have st : stageAt s p j.val = s.next.process + w.refreshCost + j.val*w.passCost := rfl
  have a3 := Nat.mul_le_mul_right w.passCost (show j.val+1 ≤ 3 from j.isLt)
  rw [Nat.succ_mul] at a3
  have ag : (current (D.site v x t i).blur).head.age = Wave.count s.next i t :=
    (Seed.located cl root addr).2.trans (Nat.mod_eq_of_lt (by omega))
  have vi : Access.visit p (D.site v x t i).blur = w := by
    have a : (current (D.site v x t i).blur).head.addr = i := (Seed.located cl root addr).1
    rw [Access.visit,a];rfl
  have ar : Protection.afterRead w = afterRead (bench p s) := rfl
  have bg : Protection.begin w = s.next.process + w.refreshCost := rfl
  have en : Protection.endAt w =
      s.next.process + w.refreshCost + (3*w.passCost + w.gap) := rfl
  have dst : Slot.vote j.val < 30 := by unfold Slot.vote;omega
  rw [st] at lo hi
  refine B.railedIn (by rw [vi,ag,bg];omega) (by rw [vi,ag,en];omega) ?_ np ?_
  · have e : Wave.count s.next i t - Protection.begin w = j.val*w.passCost +
        (Protection.afterRead w + (Wave.count s.next i t -
          (s.next.process + w.refreshCost + j.val*w.passCost + afterRead (bench p s)))) := by
      rw [bg,ar];omega
    rw [vi,ag,e,encodeAt _ _ w j.isLt (by omega)]
    rfl
  rw [codec]
  exact (Warp.headers (k:=8) (head s.next .complement (whole resultSlot) (Slot.vote j.val) i
    (Wave.count s.next i t-(stageAt s p j.val+afterRead (bench p s)))) ok (by simp only [head,Int.toNat_natCast];exact b)
    (Or.inl rfl) rfl (Or.inl dst)
    (show Warp.away 8 (Slot.vote j.val) by unfold Warp.away;fin_cases j <;> decide)).2.1

include cap
theorem candidate (j : Fin 3) :
    let n := stageAt s p j.val + afterRead (bench p s)
    paidAt s.next r n (Slot.vote j.val) (parallel v D x) =
      (Stripes.code (Height.degree s.next r)
        (Header.identity (Height.checks s.next) (Seed.width s+1))
        (Height.header_room s.next ok)).encode
          (original v D x r n resultSlot) := by
  intro n
  have u := put h reads md setup ok codec j
  have l : Slot.vote j.val < 30 := by unfold Slot.vote;omega
  have q := simultaneously reads.cost cap ok codec (Or.inl rfl) (Or.inl l) u
  rw [starting reads.cost cap codec (by decide : resultSlot < 30) l u ok] at q
  exact q


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

