module

public import Gacs.Paper.Uniform.LiveCmdArrival
public import Gacs.Paper.Uniform.LiveOperands

/-! §19.11. The word already delivered to every member is
the encoded local order of the actual upper switch. No new
shape or compilation assumption at the next rank. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}

theorem nextShape (b : Funded v (task y)) : Shape m (task y) := by
  let q : Upper.Raw s.next.next (slots Access.fixed s.next.next) :=
    ⟨false,Control.blankData s.next.next.next,fun _ => false⟩
  let z : Triple s.next := ⟨q,fun _ => q,fun _ => false⟩
  have e : Funded v (task z) := ⟨rfl,b.count,b.fund,b.threshold,b.ready,b.ample⟩
  exact e.shape (task y) rfl

theorem intendedCode (b : Funded v (task y)) (a : Kept (task y)) :
    intended v y = p.active (task y).blur := by
  let z := task y
  let B := z.slots.bus z.bottom
  have e : B.order (answer (machine v) z) =
      fun i => (p.active z.blur).testBit i.val :=
    funext (v.orders (extra m) (suffix m) z (nextShape b) a.1 a.2)
  change Nat.ofBits (B.order (answer (machine v) z)) = _
  rw [e,Nat.ofBits_testBit]
  exact Nat.mod_eq_of_lt (Literal.order_fits z.blur)

theorem modeCode (b : Funded v (task y)) (a : Kept (task y)) :
    intended v y % 4 =
      2 + (updateBranch (task y).s (current (task y).blur).head).toNat := by
  rw [intendedCode b a]
  unfold Plan.active Orders.emit Bus.encodeOrder
  dsimp only
  change (2+4*_ + (updateBranch (task y).s (current (task y).blur).head).toNat)%4 = _
  have := Bool.toNat_le (updateBranch (task y).s (current (task y).blur).head)
  omega

theorem opcode (b : Funded v (task y)) (a : Kept (task y)) :
    let B := simulated s.next (utility s.next.next)
    Live.symbol s.next (utility s.next.next) (intended v y) =
      expected B (Instruction.word B (intended v y)) (p.call (task y).blur).effect.orders := by
  rw [intendedCode b a]
  exact (Bus.decoded_command _ _ _ _ _ (Instruction.digit _ _)).2

end
end Gacs.Paper.Uniform.Live.Desk.Wave

