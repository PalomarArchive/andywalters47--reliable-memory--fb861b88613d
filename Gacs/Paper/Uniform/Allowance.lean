module

public import Gacs.Paper.Uniform.BitBill
public import Gacs.Paper.Uniform.Witness

/-! I → Design.interpreter. Use the actual unpadded binary
parameters and a fixed per-design allowance for scalar utility.
No dependence of this multiplier on level or packet size. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Twenty Frontier
open Nine (Params Rules digits text)
noncomputable section

private theorem twice {t : Nine.Bits} {F : Params} (e : t ∈ F) :
    2*t.length ≤ (Process.directory F).length := by
  induction F with
  | nil => contradiction
  | cons a F ih =>
    rw [Process.dir_size]
    rcases List.mem_cons.mp e with h|h
    · subst t; omega
    specialize ih h; omega

theorem described (P : Rules) (s : Level) (a : Upper.Sizes) :
    basis s ≤ (text P (Template.settings s a)).length := by
  let F := Template.settings s a
  have q : F[9]? = some (digits s.next.Q) := rfl
  have u : F[10]? = some (digits s.next.U) := rfl
  have x := twice (List.mem_of_getElem? q)
  have y := twice (List.mem_of_getElem? u)
  rw [count_digits] at x y
  rw [Nine.text_length,basis]
  change _ ≤ _ + (Process.directory F).length
  omega

def multiplier (A h : ℕ) := A + 357 + 11*h
def affordable (A : ℕ) (s : Level) (u : ℕ) := u ≤ A * (basis s + 1)

theorem linear (s : Level) (a : Upper.Sizes) (A : ℕ) (h : affordable A s a.utility) :
    Upper.total s a ≤ multiplier A s.plan.h * (basis s+1) := by
  apply le_trans (scalar s a)
  unfold multiplier
  unfold affordable at h
  have e := Nat.zero_le (s.plan.h*basis s)
  linarith

theorem narrow (P : Rules) (s : Level) (a : Upper.Sizes) (A : ℕ)
    (h : affordable A s a.utility) :
    Uniform.narrow P (Template.more s a) (multiplier A s.plan.h) (Upper.total s a) := by
  apply le_trans (linear s a A h)
  apply Nat.mul_le_mul_left
  have z := Nat.succ_le_succ (described P s a)
  exact z.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

private theorem count_le (n : ℕ) (p : 0 < n) : count n ≤ n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le p.ne')

theorem bit_floor (s : Level) : s.plan.R * s.U ≤ width s := by
  apply le_trans _ (length_paid s.plan s.n)
  apply Nat.mul_le_mul_left
  rw [Twelve.elapsed s]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem scalar_fit (s : Level) (a : Upper.Sizes) (A : ℕ) (h : affordable A s a.utility)
    (big : 3 * multiplier A s.plan.h ≤ s.plan.R) :
    Upper.total s a ≤ width s.next := by
  have x : 0 < s.next.Q := (lengths s.plan (s.n+1)).2.2.2.1
  have l : s.next.Q ≤ s.next.U := (Nat.le_mul_of_pos_left _
    (lengths s.plan (s.n+1)).2.1).trans (scaled s.next)
  have y := x.trans_le l
  have k : basis s+1 ≤ 3*s.next.U := by
    have := count_le s.next.Q x
    have := count_le s.next.U y
    unfold basis; omega
  apply le_trans (linear s a A h)
  apply le_trans (Nat.mul_le_mul_left _ k)
  rw [← mul_assoc,mul_comm _ 3]
  exact (Nat.mul_le_mul_right _ big).trans (bit_floor s.next)

/-- All full packets, the auxiliary bank, binary controller,
and fresh mark fit in the physical upper capacity at once. -/
theorem letter (s : Level) (u A : ℕ) (h : affordable A s u)
    (big : 3 * multiplier A s.plan.h ≤ s.plan.R) :
    Binary.width s.next + Upper.aux s (layout s u) + 1 ≤ cap s.plan (s.n+1) := by
  apply occupied
  apply le_trans _ (scalar_fit s (layout s u) A h big)
  change _ ≤ Binary.width s.next + u + (3 + _)
  omega

end
end Gacs.Paper.Uniform.Fabric
