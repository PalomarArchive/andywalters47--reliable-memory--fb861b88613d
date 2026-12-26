module

public import Gacs.Paper.Uniform.BootReady

/-! I → 11.6. The five scalar registers and one reply bit
fit the existing logarithmic allowance for every level.
Unused higher registers still pay their own allowance. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Twelve Frontier
open scoped Eval
noncomputable section

variable (α : Type) [Fintype α]
def footprint (s : Level) := Table.size (Record α) + 1 + 5*(Binary.address s.next).width

theorem price (s : Level) (A h : ℕ) (k : Fabric.affordable A s h) :
    Fabric.affordable (A + Table.size (Record α) + 16) s (footprint α s + h) := by
  have e : (Binary.address s.next).width ≤ Fabric.count s.next.Q + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have l := Fabric.count_lt s.next.Q
    norm_num; omega
  unfold Fabric.affordable at *
  unfold footprint Fabric.basis at *
  nlinarith [Nat.zero_le (Table.size (Record α) * Fabric.count s.next.Q),
    Nat.zero_le (Table.size (Record α) * Fabric.count s.next.U)]

theorem room_of (x : Sample) (e : footprint α x.bottom ≤ x.slots.utility) :
    fullWidth (Record α) x := by
  unfold footprint at e
  unfold fullWidth reserve width Sample.s
  omega

end
end Gacs.Paper.Uniform.Template.Boot
