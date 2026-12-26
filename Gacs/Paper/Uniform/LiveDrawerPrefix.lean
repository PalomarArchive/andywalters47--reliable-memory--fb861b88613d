module

public import Gacs.Paper.Uniform.LiveReturnCommon

/-! §19.11. Read the three real decoded arguments in order.
The first and last arguments are from the left and right neighbors.
For each one, exclude later writes on the whole prefix. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def old (k : ℕ) := 1 ≤ k ∧ k ≤ 3
def candidate (k : ℕ) := 5 ≤ k ∧ k < 8
def resident (k : ℕ) := old k ∨ candidate k
def reserved (k : ℕ) := resident k ∨ 8 ≤ k ∧ k ≤ 10
def excluded (r k : ℕ) := resident k ∧ k ≠ Slot.vote r

def ord : Option Bool → ℕ
  | none => 1
  | some false => 0
  | some true => 2

theorem ordinal (side : Option Bool) : ord side < 3 := by rcases side with _|(_|_) <;> decide
theorem whereAt (side : Option Bool) : Live.home side = Slot.arg (ord side) := by
  rcases side with _|(_|_) <;> rfl

theorem originBound (side : Option Bool) : old (inputAt side) := inputLimits side
theorem away (side : Option Bool) : reserved (Live.home side) :=
  .inr (by rw [whereAt];unfold Slot.arg; have := ordinal side;omega)

variable (u : Visit) {w ℓ : ℕ} (c : Command u.s w ℓ) (r : ℕ)
def target (u : Visit) (side : Option Bool) := startArgs u + ord side*u.code
def endAt (u : Visit) (side : Option Bool) := target u side + u.code

theorem inPrefix (side : Option Bool) : endAt u side ≤ beforePost u := by
  have b := Nat.mul_le_mul_right u.code (ordinal side)
  rw [Nat.succ_mul] at b
  unfold beforePost endAt target
  omega

theorem decodeAt (side : Option Bool) (b : t < u.code) :
    u.pass c r (target u side+t) = u.comp true (inputAt side) (Live.home side) t := by
  have hi : target u side+t < beforePost u := Nat.lt_of_lt_of_le (Nat.add_lt_add_left b _) (inPrefix u side)
  have div : (ord side*u.code+t)/u.code = ord side := by
    rw [Nat.mul_comm,Nat.mul_add_div (lengthCode u),Nat.div_eq_of_lt b,Nat.add_zero]
  have rem : (ord side*u.code+t)%u.code = t := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  rw [atStart _ _ _ hi,ite_eq_right (show ¬(target u side+t < startArgs u) by unfold target;omega)]
  simp only [target,Nat.add_assoc,Nat.add_sub_cancel_left,div,rem]
  rcases side with _|(_|_) <;> rfl

theorem avoids (s : Level) (side : Option Bool) (a : t < beforePost u) :
    Excludes s (u.pass c r t) (fun k => resident k ∨ (k = Live.home side ∧ endAt u side ≤ t)) := by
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
  have small : j < 4 := (Nat.div_lt_iff_lt_mul (lengthCode u)).mpr (by omega)
  split
  · apply fromLocal (Recover.direct _ _ _ resultSlot _ (by decide))
    intro k _ e
    have := ordinal side
    rw [whereAt] at e
    unfold resident old candidate Slot.arg at e
    exact ite_eq_right (show k ≠ resultSlot by unfold resultSlot Slot.plUpdate;omega)
  apply fromLocal (Recover.direct _ _ _ (Slot.arg j) _ (by unfold Slot.arg;omega))
  intro k _ e
  apply ite_eq_right
  have lim : endAt u side ≤ t → ord side+1 ≤ j := by
    intro h
    unfold endAt target at h
    exact (Nat.le_div_iff_mul_le (lengthCode u)).mpr (by rw [Nat.succ_mul];omega)
  rw [whereAt] at e
  unfold resident old candidate Slot.arg at e
  unfold Slot.arg
  have := Nat.zero_le j
  omega


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
