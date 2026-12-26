module

public import Gacs.Paper.Uniform.LiveStore
public import Gacs.Paper.Uniform.Allowance

/-! I → F. Every stored stamp and every still-shifting
command is charged. The caller supplies the size of the
fixed Cpt/decision alphabet. The top three and the bottom
two address-sized registers remain reserved for 19.5. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Store
open Twelve Twenty Frontier Fabric

variable (s : Level)

def address := (Binary.address s).width
def reserve (fixed : ℕ) := fixed + 1 + 5*address s + size s
def coefficient (fixed h : ℕ) := fixed + 245 + 33*h

theorem closePacket : s.next.P ≤ s.Q := by
  have h := Eleven.integral_track s.plan s.n
  have d : s.next.P ∣ s.Q := ⟨_,h.1.symm⟩
  exact Nat.le_of_dvd (by have := (stages s).1; omega) d

theorem manyMail : mailCount s ≤ s.Q :=
  (Fabric.boxes s).trans (closePacket s)

theorem busBound :
    wide s ≤ 4 + 4*count s.Q + s.plan.h*(11+4*count s.Q) := by
  have p := Fabric.small (closePacket s)
  have m := Fabric.small (manyMail s)
  have e := Nat.mul_le_mul (show mailCount s ≤ s.plan.h from Nat.sub_le _ _)
    (show Bus.moveBits s + Bus.gateBits s ≤ 11 + 4*count s.Q by
      unfold Bus.gateBits Bus.moveBits Bus.mailboxBits
      omega)
  unfold wide Bus.orderBits Bus.copyBits Bus.payloadBits Bus.mailboxBits
  omega

theorem addr : address s ≤ count s.Q+3 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have h := count_lt s.Q
  norm_num
  omega

theorem cost (fixed : ℕ) :
    reserve s fixed ≤ coefficient fixed s.plan.h * (count s.Q + count s.U + 1) := by
  have h : digits s ≤ count s.U := Fabric.small (le_refl _)
  unfold reserve coefficient
  rw [width]
  linarith only [h,busBound s,addr s,Nat.zero_le (fixed*count s.Q),
    Nat.zero_le (fixed*count s.U),Nat.zero_le (s.plan.h*count s.Q),
    Nat.zero_le (s.plan.h*count s.U),Nat.zero_le (count s.U),Nat.zero_le (count s.Q)]

/-- This is the scalar premise of Fabric.run at every level. -/
theorem affordable (fixed : ℕ) :
    Fabric.affordable (coefficient fixed s.plan.h) s (reserve s.next fixed) :=
  cost s.next fixed

theorem slots (h : 129 ≤ s.plan.h) : Slot.boxes ≤ mailCount s := by
  unfold Slot.boxes mailCount
  omega

theorem raw (p : Panel) (z : ℕ) : (format s).ok (strip (load s p z)) := by
  have e : ∀ v : Data, strip (replace p v) = v := by
    rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    simp [strip,replace]
  rw [load,e]
  exact (format s).valid _

end Gacs.Paper.Uniform.Live.Store
