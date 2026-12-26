module

public import Gacs.Paper.Uniform.Fabric

/-! I → Design.interpreter. Exact exposed width of the
controller and §19.8 descriptors. Use actual binary lengths
of Q and U. The packet size is absent from this bill. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Twenty Frontier
noncomputable section

def count (k : ℕ) := k.log2 + 1
def basis (s : Level) := count s.next.Q + count s.next.U

theorem count_digits (k : ℕ) : (Nine.digits k).length = count k := by
  simp [Nine.digits,Nine.binary,count]

/-- Three address fields, two bounded ages, the stage endpoint
size and residence, plus 337 fixed bits under this version of Control. -/
theorem control_width (s : Level) : Binary.width s =
    3*Nat.clog 2 (5*s.Q) + 2*Nat.clog 2 s.U + Nat.clog 2 (5*s.Q+1) +
    Nat.clog 2 (s.U + 5*s.plan.R*s.Q) + Nat.clog 2 (100*s.U+1) + 337 := by
  have a : Binary.localData.width = 320 := by decide
  have b : Binary.pin.width = 7 := by decide
  have c : Binary.kind.width = 3 := by decide
  simp only [Binary.width,Binary.record,Binary.cell,Binary.head,Binary.pair,Binary.bit,
    Binary.address,Binary.via,Binary.both,Binary.number,a,b,c]
  omega

theorem count_lt (k : ℕ) : k < 2^(count k) := Nat.lt_log2_self

theorem small {a b : ℕ} (h : a ≤ b) : Nat.clog 2 a ≤ count b :=
  Nat.clog_le_of_le_pow (h.trans (count_lt b).le)

private theorem scale {a b : ℕ} (h : a ≤ 6*b+1) : Nat.clog 2 a ≤ count b+3 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have k := count_lt b
  norm_num; omega

theorem scaled (s : Level) : s.plan.R*s.Q ≤ s.U := by
  have p : 0 < s.next.P := (lengths s.plan (s.n+1)).2.2.1
  have h : s.plan.R ≤ s.plan.R*s.next.P := Nat.le_mul_of_pos_right _ p
  have e := Nat.mul_le_mul_right s.Q h
  unfold Level.U Level.stop Level.growing
  omega

theorem control_cost (s : Level) :
    Binary.width s ≤ 4*count s.Q + 4*count s.U + 357 := by
  rw [control_width]
  have x : Nat.clog 2 (5*s.Q) ≤ count s.Q+3 := scale (by omega)
  have y : Nat.clog 2 (5*s.Q+1) ≤ count s.Q+3 := scale (by omega)
  have z : Nat.clog 2 (s.U+5*s.plan.R*s.Q) ≤ count s.U+1 := by
    have p : 5 ≤ s.next.P := le_trans (by decide : 5 ≤ 9)
      (s.plan.wide.trans (divides_colony s.plan (s.n+1)).1)
    have f : 5*s.plan.R*s.Q ≤ s.U := by
      have h := Nat.mul_le_mul_right s.Q (Nat.mul_le_mul_left s.plan.R p)
      rw [Nat.mul_comm s.plan.R 5] at h
      unfold Level.U Level.stop Level.growing
      omega
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := count_lt s.U
    omega
  have r : Nat.clog 2 (100*s.U+1) ≤ count s.U+7 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have u := count_lt s.U
    norm_num
    omega
  have a := small (le_refl s.U)
  omega

theorem population (s : Level) : s.P ≤ s.Q := by
  apply (Nat.pow_le_pow_left s.plan.bounded (s.n+1)).trans
  exact Nat.pow_le_pow_right (lengths s.plan s.n).2.1 (by omega : s.n+1 ≤ s.n+2)

theorem boxes (s : Level) : mailCount s ≤ s.next.P :=
  (Nat.sub_le _ _).trans (s.plan.narrow.trans (divides_colony s.plan (s.n+1)).1)

theorem order_cost (s : Level) (a : Upper.Sizes) :
    (a.bus s).orderBits ≤ 4 + 4*count s.next.Q + s.plan.h*(11+4*count s.next.Q) := by
  have p := small (population s.next)
  have m := small ((boxes s).trans (population s.next))
  have e := Nat.mul_le_mul (show mailCount s ≤ s.plan.h from Nat.sub_le _ _)
    (show Bus.moveBits s + Bus.gateBits s ≤ 11 + 4*count s.next.Q by
      unfold Bus.gateBits Bus.moveBits
      change Nat.clog 2 (mailCount s) ≤ _ at m
      unfold Bus.mailboxBits
      omega)
  unfold Bus.orderBits Bus.copyBits Bus.payloadBits Bus.mailboxBits
  omega

/-- Allow an arbitrary number of scalar work bits in addition
to D. Three port flags and all actual descriptor widths count. -/
theorem scalar (s : Level) (a : Upper.Sizes) :
    Upper.total s a ≤ a.utility + 357 + 8*basis s + s.plan.h*(11+4*basis s) := by
  have e := control_cost s.next
  have d := order_cost s a
  have z : count s.next.Q ≤ basis s := Nat.le_add_right _ _
  have t := Nat.mul_le_mul_left s.plan.h (Nat.add_le_add_left (Nat.mul_le_mul_left 4 z) 11)
  change Binary.width s.next + a.utility + (3 + (a.bus s).orderBits) ≤ _
  have r : 7 ≤ 4 * count s.next.U := by
    have b := count_lt s.next.U
    have hi : 2 < s.next.U := by
      have := (stages s.next).1
      unfold Level.U
      omega
    by_contra! h
    have k := Nat.pow_le_pow_right (by decide : 0 < 2) (show count s.next.U ≤ 1 by omega)
    norm_num at k
    omega
  unfold basis at *
  omega

end
end Gacs.Paper.Uniform.Fabric
