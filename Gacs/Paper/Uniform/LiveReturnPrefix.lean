module

public import Gacs.Paper.Uniform.LiveReturnDates

/-! §19.11. The prefix touches Marked, the three argument
slots and Result. Only the central argument interval writes the
central argument. Check trays, Util, and the stack stay available. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


def retained (b : ℕ) := b = Slot.util ∨ 19 ≤ b ∧ b < 22

theorem overlayAct :
    installs (assign overlay)
      (Repair.modify markedSlot (.xor (none,low Slot.hold) (none,low drawSlot))) := by
  refine ⟨rfl,fun o l r => ⟨l,r,?_⟩⟩
  intro k a
  change Mail.code (overlay o) k false = _
  by_cases e : k = markedSlot
  · have h := (Prod.mk.inj a).1
    simp [Mail.code,Orders.act,overlay,e,Mail.equality,Repair.modify,low] at h ⊢
    exact h
  simp only [Mail.code,Orders.act,overlay,Mail.equality,e,false_and,ite_false,Repair.modify]
  exact a

variable (u : Visit) {w ℓ : ℕ} (c : Command u.s w ℓ) (r : ℕ)

theorem starts (s : Level) (a : t < beforePost u) :
    Excludes s (u.pass c r t)
      (fun k => retained k ∨ (k = Slot.arg 1 ∧ startArgs u + 2*u.code ≤ t)) := by
  rw [atStart _ _ _ a]
  dsimp only
  split
  · split
    · exact vacated _ _
    apply fromLocal overlayAct
    intro k lim _
    exact ite_eq_right (show k ≠ markedSlot by unfold markedSlot Slot.work;omega)
  unfold beforePost at a
  let j := (t-startArgs u)/u.code
  have small : j < 4 := by
    have := lengthCode u
    exact (Nat.div_lt_iff_lt_mul this).mpr (by omega)
  split
  · apply fromLocal (Recover.direct _ _ _ resultSlot _ (by decide))
    intro k _ e
    unfold retained Slot.util Slot.arg at e
    exact ite_eq_right (show k ≠ resultSlot by unfold resultSlot Slot.plUpdate;omega)
  apply fromLocal (Recover.direct _ _ _ (Slot.arg j) _ (by unfold Slot.arg;omega))
  intro k _ e
  apply ite_eq_right
  have lim : startArgs u + 2*u.code ≤ t → 2 ≤ j := by
    intro h
    exact (Nat.le_div_iff_mul_le (lengthCode u)).mpr (by omega)
  unfold retained Slot.util Slot.arg at e
  unfold Slot.arg
  have := Nat.zero_le j
  omega

theorem terminal (s : Level) (b : r < 3) (t : ℕ) :
    Excludes s (u.pass c r (afterRead u+t)) retained := by
  rw [atMark]
  apply fromLocal (Recover.direct _ _ _ _ _ (by unfold Slot.vote;omega))
  intro k _ e
  unfold retained Slot.util at e
  exact ite_eq_right (show k ≠ Slot.vote r by unfold Slot.vote;omega)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
