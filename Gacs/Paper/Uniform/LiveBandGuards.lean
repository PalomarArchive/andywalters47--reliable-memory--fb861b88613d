module

public import Gacs.Paper.Uniform.LiveBandForward

/-! §19.11. List the actual destinations during each protected pass, including operand copies, the local gate and overlay. Neither the old redundancy nor another pass's votes can be changed there. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


def outside (k : ℕ) := k ≤ 7 ∨ 19 ≤ k ∧ k < 22

theorem bounds (c : outside k) (y : 8 ≤ j ∧ j ≤ 10 ∨ j = 17 ∨ 22 ≤ j) : k ≠ j := by
  unfold outside at c;omega

theorem load (s : Level) (u : Visit) (l : outside k)
    (a b d t : ℕ) (high : d < 3) :
    untouched s (Live.copy (transferOne u.s (Live.low a) (loadSlot d) b 0
      (Live.span u.s) t)) k := by
  apply along _ _ _ (Slot.toUpdate d)
  · unfold Slot.toUpdate;omega
  · exact bounds l (by unfold Slot.toUpdate;omega)
  unfold outside at l;omega

variable (s : Level) (u : Visit) {w ℓ : ℕ} (command : Command u.s w ℓ) (l : outside k)
include l

theorem operation (j : Box u.s) (t : ℕ) :
    untouched s (u.doOne command j t) k := by
  unfold Visit.doOne
  dsimp only
  split
  next active =>
    have b : t/(20*u.s.Q) < 3 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 20*u.s.Q)).mpr (by omega)
    split
    · exact Bands.idle _ _
    exact Bands.load s u l _ _ _ _ b
  split
  · split
    · apply Bands.gate
      intro o f b a
      have g : Slot.box k b ≠ answer := fun e =>
        bounds l (j:=Slot.updated) (by unfold Slot.updated;omega) (by
          unfold answer Live.low at e;rw [Mail.equality] at e;exact e.1)
      exact ⟨f,by simpa only [Mail.code,Orders.act,ite_eq_right g] using a⟩
    exact Bands.idle _ _
  exact along _ _ _ _ _ _ _ _ (by decide) (bounds l (by unfold resultSlot Slot.plUpdate;omega))
    (by unfold outside at l;omega)

theorem bank (t : ℕ) : untouched s (u.fillBank command t) k := by
  unfold Visit.fillBank
  dsimp only
  split
  · exact operation _ _ _ l _ _
  exact Bands.idle _ _

theorem transfer (t : ℕ) : untouched s (u.stage command t) k := by
  unfold Visit.stage
  split
  · exact Bands.idle _ _
  split
  · exact outward _ _ _ _ _ _ (by decide) (bounds l (by unfold Slot.refresh;omega))
      (by unfold outside at l;omega)
  exact Bands.codec s u _ true _ _ _ (by unfold outside at l;omega)
    (bounds l (j:=postSlot) (by unfold postSlot Slot.plUpdate;omega))

theorem returns (t : ℕ) (a : k ≠ Slot.check j) :
    untouched s (u.readBack command j t) k := by
  unfold Visit.readBack
  split
  · exact Bands.idle _ _
  dsimp only
  split
  · exact along _ _ _ _ _ _ _ _ (by decide) (bounds l (by unfold readSlot Slot.plUpdate;omega))
      (by unfold outside at l;omega)
  exact Bands.codec s u _ false _ _ _ (by unfold outside at l;omega) a

theorem corrected : untouched s (assign overlay) k := by
  apply Bands.gate
  intro o f b a
  have n : k ≠ markedSlot := bounds l (by unfold markedSlot Slot.work;omega)
  exact ⟨f,by simpa only [Mail.code,overlay,Orders.act,Mail.equality,n,false_and,ite_false]
    using a⟩

theorem pass (t : ℕ) (a : k ≠ Slot.check j) (b : k ≠ Slot.vote j) :
    untouched s (u.pass command j t) k := by
  have bound : k < 30 := by unfold outside at l;omega
  unfold Visit.pass
  dsimp only
  split
  · exact Bands.idle _ _
  split
  · exact corrected _ l
  split
  next e =>
    have z : (t-u.gap-u.s.Q)/u.code < 4 :=
      (Nat.div_lt_iff_lt_mul (lengthCode u)).mpr e
    split
    · exact Bands.codec s u _ true _ _ _ bound
        (bounds l (j:=resultSlot) (by unfold resultSlot Slot.plUpdate;omega))
    next diff =>
      simp only [beq_iff_eq] at diff
      exact Bands.codec s u _ true _ _ _ bound
        (bounds l (j:=Slot.arg ((t-u.gap-u.s.Q)/u.code)) (Or.inl ⟨Nat.le_add_right 8 _,by unfold Slot.arg;omega⟩))
  split
  · exact Bands.transfer _ _ _ l _
  split
  · exact Bands.bank _ _ _ l _
  split
  · exact Bands.returns _ _ _ l _ a
  exact Bands.codec s u _ false _ _ _ bound b


end
end Gacs.Paper.Uniform.Live.Parity.Bands

