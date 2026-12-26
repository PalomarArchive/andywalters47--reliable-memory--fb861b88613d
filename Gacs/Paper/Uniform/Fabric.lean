module

public import Gacs.Paper.Frontier.Upper
public import Gacs.Paper.S11.PacketChecks

/-! I → F. Real widths and tracks for the §19.8 command
interpreter, using the integer choice in §11.6. One encoded
track packet occupies Q/P* columns of payload. Equation 19.9
spreads a decoded packet over P times that many columns. Each
of those columns carries one complete lower field packet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Twenty Frontier
open Strong (Word)
noncomputable section

variable (s : Level)

def width := portion s.plan s.n
def columns := packetLength s.plan s.n
def span := s.P * columns s

/-- The packet argument is an upper field packet, including all
of its bits. The number of narrow utility bits is independent. -/
def layout (u : ℕ) : Upper.Sizes := ⟨u,width s.next⟩

theorem physical : s.next.P * columns s = s.Q := (integral_track s.plan s.n).1

theorem spread : s.plan.a * span s = s.Q := by
  rw [span,← mul_assoc,← physical s]
  exact congrArg (· * columns s) (pack_eq s.plan s.n).2.symm

theorem packet : span s * width s = width s.next := by
  have t : s.plan.a * width s.next = s.Q * width s := portion_scale s.plan s.n
  apply Nat.eq_of_mul_eq_mul_left (lengths s.plan s.n).1
  rw [← mul_assoc,spread,t]

theorem payload : s.P * width s = pay s.plan s.n := (exact_portion s.plan s.n).1

theorem fits : span s ≤ s.Q := by
  rw [← spread s]
  exact Nat.le_mul_of_pos_left _ (lengths s.plan s.n).1

/-- All decoded mail slots fit contiguously in one distributed
lane, separate from a neighbor's and the local one. This does
not charge an independent Q-cell lane per packet. -/
theorem mail_fits : mailCount s * span s ≤ s.Q := by
  rw [← spread s]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans s.plan.narrow)

/-- Including all possible values of all auxiliary slots and
one fresh bit. The exposing scalar tape has a separate bill. -/
theorem occupied (u : ℕ) (room : Binary.width s.next + u + 1 ≤ width s.next) :
    Binary.width s.next + Upper.aux s (layout s u) + 1 ≤ cap s.plan (s.n+1) := by
  have e : mailCount s+1 = s.plan.h := Nat.sub_add_cancel s.plan.nonempty
  rw [split_cap,← e,← add_assoc,Nat.succ_mul]
  change Binary.width s.next + (u + (s.next.P + mailCount s)*width s.next) + 1 ≤
    (s.next.P + mailCount s)*width s.next + width s.next
  omega

/-- Integer capacity for all m full bandwidth fields, and one
further portion reserved for narrow fields. This is the cost of
the nonpayload projection, separate from payload capacity. -/
theorem work_room (m : ℕ) (room : 2*m+1 ≤ s.plan.h) :
    m * reserveBits s.plan s.n + width s ≤ complement s.plan s.n := by
  have h : m * reserveBits s.plan s.n ≤ m*(2*width s) :=
    Nat.mul_le_mul_left _ (reserved s.plan s.n).2
  apply le_trans (Nat.add_le_add_right h (width s))
  rw [← mul_assoc,mul_comm m 2,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ room

/-- In the literal field order, this bijection gives the
bit index inside an upper packet of a displayed lower word
at a particular column. -/
def address : (Fin (span s) × Fin (width s)) ≃ Fin (width s.next) :=
  finProdFinEquiv.trans (finCongr (packet s))

def read (a : Word (width s.next)) (i : Fin (span s)) : Word (width s) :=
  fun j => a (address s (i,j))

def gather (a : Fin (span s) → Word (width s)) : Word (width s.next) :=
  fun j => a ((address s).symm j).1 ((address s).symm j).2

theorem assemble (a : Word (width s.next)) : gather s (read s a) = a := by
  funext j; simp [gather,read]

theorem unpack (a : Fin (span s) → Word (width s)) : read s (gather s a) = a := by
  funext i j; simp [gather,read]

end
end Gacs.Paper.Uniform.Fabric
