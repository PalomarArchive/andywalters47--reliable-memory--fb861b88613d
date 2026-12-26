module

public import Gacs.Paper.Uniform.LiveFinalBand
public import Gacs.Paper.Uniform.LiveParityUntouched

@[expose] public section

namespace Gacs.Paper.Uniform.Live.TailRails
open Eleven Twelve Thirteen Seventeen Twenty Access Template Parity
open scoped Classical Template.Eval Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {s : Level} {i : Ten.Input View} {x : Face} {z : ℕ}


open Pulse.BusRun

theorem decodeFree (v : Visit) (t : ℕ) (b : Bool) :
    clearAt (Recover.Receiver.program
      ⟨v.s,v.addr,t,.complement,true,whole Slot.buffer,whole resultSlot⟩).narrow
      (Slot.box Slot.hold b) := by
  apply Recover.Receiver.quietOrderAt
  · exact ⟨rfl,rfl,by exact (by decide : Slot.buffer < 30),by exact (by decide : resultSlot < 30)⟩
  · unfold Recover.Tree.Reserved; cases b <;> decide
  · change Slot.box Slot.hold b ≠ 2*resultSlot
    cases b <;> decide

theorem encodeFree {d : ℕ} (v : Visit) (ok : Height.Scale v.s.plan d)
    (pitch : v.addr.toNat < v.s.Q) (t : ℕ) (b : Bool) (r : Fin 3) :
    clearAt (Recover.Receiver.program
      ⟨v.s,v.addr,t,.complement,false,whole resultSlot,whole (Slot.vote r.val)⟩).narrow
        (Slot.box Slot.hold b) := by
  let u : Need := ⟨v.s,v.addr,t,.complement,false,whole resultSlot,whole (Slot.vote r.val)⟩
  have c : ¬ Recover.Receiver.pending u := fun h => Bool.false_ne_true h.2.1
  have n : ¬ Syntax.preserve u := by
    intro h
    change false = true ∨ 5+r.val = 30 ∨ 5+r.val = 31 at h
    rcases h with h|h|h
    · cases h
    · omega
    · omega
  have dst : u.output.slot < 30 := by change 5+r.val < 30; omega
  have other : Warp.away (Slot.box Slot.hold b) u.output.slot := by
    change Warp.away _ (Slot.vote r.val)
    unfold Warp.away
    fin_cases r <;> cases b <;> decide
  change clearAt (Recover.Receiver.program u).narrow _
  rw [Recover.Receiver.off (by exact (by decide : (0:ℕ) ≠ 7)) c
    (by exact (by decide : (0:ℕ) ≠ 3)) (by exact (by decide : (0:ℕ) ≠ 4))]
  change clearAt (Syntax.narrow u) _
  rw [Syntax.narrow,ite_eq_right n,ite_eq_left (show Syntax.header u from .inl rfl)]
  exact Warp.silentOn ok pitch (.inl dst) t other (Warp.prepared u other).2

theorem quietBranch {d : ℕ} (v : Visit) (ok : Height.Scale v.s.plan d)
    (pitch : v.addr.toNat < v.s.Q) (last t : ℕ) (b : Bool) :
    clearAt (Protection.branch last Recover.Receiver.program v t) (Slot.box Slot.hold b) := by
  rw [Protection.branch]
  split
  next active =>
    have e : t / v.passCost < 3 := (Nat.div_lt_iff_lt_mul
      (show 0 < v.passCost by omega)).2 active
    rw [Protection.pass,Protection.passWire]
    split
    · exact ⟨rfl,rfl,rfl⟩
    split
    · cases b <;> exact ⟨rfl,rfl,rfl⟩
    split
    · exact ⟨rfl,rfl,rfl⟩
    split
    · exact decodeFree v _ b
    split
    · split <;> cases b <;> exact ⟨rfl,rfl,rfl⟩
    exact encodeFree v ok pitch _ b ⟨_,e⟩
  split
  · exact ⟨rfl,rfl,rfl⟩
  split <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem untouched (i : Ten.Input View) (b : Bool) {o : Orders}
    (clear : clearAt o (Slot.box Slot.hold b)) :
    held (lanes i o) b = held i.center.old.narrow b := by
  obtain ⟨put,move,act⟩ := clear
  have e : Ribbon.stored (Slot.box Slot.hold b) = true := by cases b <;> decide
  unfold held lanes
  simp [weave,visible,put,move,act,e,screen,actBit]

end
end Gacs.Paper.Uniform.Live.TailRails
