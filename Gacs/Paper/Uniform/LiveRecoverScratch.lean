module

public import Gacs.Paper.Uniform.LiveRecoverBroadcast

/-! §19.1. Distinguish the scan work registers (92–95 and the staging copy at 91) from saved data. In particular, the received field word, trial, fallback and all eight original moments survive each residual test. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {x : Trace} {a b : Register}

def Saved (b : Register) := External b.val ∧ b ≠ pending

theorem savedMoment (k : ℕ) : Saved (moment k) := by
  unfold Saved External carrier result moment pending Slot.boxes
  constructor
  · simp only;omega
  intro q
  have v := congrArg Subtype.val q
  dsimp only at v
  omega

theorem memReceived : Saved received := by unfold Saved External;decide
theorem memProposed : Saved proposed := by unfold Saved External;decide
theorem memContender : Saved contender := by unfold Saved External;decide
theorem memPassed : Saved passed := by unfold Saved External;decide

theorem Spreads.frozen (p : Spreads d n x t a) (h : Saved b) (off : b ≠ a) :
    slot d n x (t+delay n (RS.width d)) b = slot d n x t b := by
  obtain ⟨first,next⟩ := split_run p
  obtain ⟨second,next⟩ := split_run next
  obtain ⟨third,last⟩ := split_run next
  rw [delay,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  funext g i
  have f : RS.width d*g.val+i.val < widthOf d n := by have := bounds g d;omega
  have c := last.unchanged h.1.2 f (fun _ _ => other _ (fun e => off (Subtype.ext e)))
  have v := second.unchanged h.1.2 f (fun _ _ => other _ (fun e => h.2 (Subtype.ext e)))
  exact c.trans ((private_slot third f h.1).trans
    (v.trans (spare first f h.1.2 h.1.1)))

theorem Spreads.moment (p : Spreads d n x t a) (h : External a.val)
    {y : Fin n → Wire.Row d} (f : ∀ i, slot d n x t pending i =
      Wire.mul (y i) (Wire.power (Wire.point d i.val) (j+1))) (g : Fin n) :
    slot d n x (t+delay n (RS.width d)) a g = Wire.scan y j := by
  rw [p.all h,Wire.scan,Wire.cache_id]
  exact congrArg Wire.total (funext f)

end Gacs.Paper.Uniform.Live.Recover.Tree

