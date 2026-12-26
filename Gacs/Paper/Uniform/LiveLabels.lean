module

public import Gacs.Paper.Uniform.LiveExchange

/-! I → F. Select the old peer and logic slices by the
current drawer. Only active-tag words supply either one.
A corrupted index is handled exactly as in Bus.command. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Twelve Twenty Template
open scoped Classical
noncomputable section

def moveOffset (s : Level) (j : ℕ) := 2+2*Bus.copyBits s+j*Bus.moveBits s
def gateOffset (s : Level) (j : ℕ) :=
  2+2*Bus.copyBits s + mailCount s*Bus.moveBits s+j*Bus.gateBits s

def gateNumber (s : Level) (n i : ℕ) :=
  if n/2%2 = 1 then n/(if i < mailCount s then 2^gateOffset s i else 0)%2^Bus.gateBits s
  else 0

def moveNumber (s : Level) (n i : ℕ) :=
  n/(if i < mailCount s then 2^moveOffset s i else 0)

def remote (s : Level) (n i : ℕ) : Option Operand :=
  let w := moveNumber s n i
  let a := w/4%2^Bus.mailboxBits s
  if n/2%2 = 1 ∧ w%2 = 1 ∧ a < mailCount s then
    some (if w/2%2 = 1 then Slot.arg 2 else Slot.arg 0,a*span s)
  else none

variable {s : Level} (b : Bus s) (n : ℕ) (j : Box s)

theorem localGate :
    (b.command (word b n)).localOp j = Bus.opOf s (gateNumber s n j.val) := by
  have h : gateOffset s j.val + Bus.gateBits s ≤ b.orderBits := by
    have l := Nat.mul_le_mul_right (Bus.gateBits s) j.isLt
    unfold gateOffset Bus.orderBits
    rw [Nat.mul_add]
    rw [Nat.succ_mul] at l
    omega
  rw [Bus.command,active]
  by_cases a : n/2%2 = 1
  · simp only [a,decide_true,↓reduceIte,Bus.gate,gateNumber,j.isLt]
    exact congrArg (Bus.opOf s) (data b n h)
  simp only [a,decide_false,Bool.false_eq_true,↓reduceIte,gateNumber]
  rfl

private theorem endpoint (s : Level) (w : ℕ) (h : w < mailCount s)
    (j : Bool) : operand (s := s) (some j,⟨w,h⟩) =
    (if j then Slot.arg 2 else Slot.arg 0,w*span s) := by cases j <;> rfl

theorem peerSlot :
    ((b.command (word b n)).peer j).map (fun v => operand (some v.1,v.2)) =
      remote s n j.val := by
  let a := moveOffset s j.val
  have h : a + Bus.moveBits s ≤ b.orderBits := by
    have l := Nat.mul_le_mul_right (Bus.moveBits s) j.isLt
    unfold a moveOffset Bus.orderBits
    rw [Nat.mul_add]
    rw [Nat.succ_mul] at l
    omega
  have lo := bit b n (k := a) (by unfold Bus.moveBits at h; omega)
  have hi := bit b n (k := a+1) (by unfold Bus.moveBits at h; omega)
  have k := data b n (k := a+2) (w := Bus.mailboxBits s) (by unfold Bus.moveBits at h; omega)
  rw [pow_add,← Nat.div_div_eq_div_mul,pow_one] at hi
  rw [pow_add,← Nat.div_div_eq_div_mul,show 2^2 = (4:ℕ) from rfl] at k
  rw [Bus.command,active]
  simp only [remote,moveNumber,j.isLt,↓reduceIte,decide_eq_true_eq]
  by_cases openTag : n/2%2 = 1
  · rw [ite_eq_left openTag]
    change ((b.peer (word b n) j).map _) = _
    unfold Bus.peer
    dsimp only
    unfold a moveOffset at lo hi k
    rw [lo,hi,k]
    simp only [openTag,true_and,decide_eq_true_eq,moveOffset]
    split <;> simp_all only [↓reduceIte, false_and,true_and,Option.map_none]
    split <;> simp_all
    erw [endpoint]
    simp
    rfl
  simp [openTag,Bus.idle]

end
end Gacs.Paper.Uniform.Live.Instruction
