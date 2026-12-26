module

public import Gacs.Paper.Uniform.Price

/-! I → 19.5, length of the self-describing prefix.
Three standard numeral encodings depend on the length n
of the complete rules: n itself, the displayed prefix length,
and its one-based successor as the Param offset. Counting
all three gives an exact finite fixed point by bounded
monotone growth. The number is chosen once, before R. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine
noncomputable section

def p (n : ℕ) := 2 * (n.log2 + 1) + 1
def cost (b n : ℕ) := b + p n + p (p n) + p (1 + p n)

theorem prefix_size (n : ℕ) : (number.write n).length = p n := number_size n

private theorem grows : Monotone p := by
  intro m n h
  have k : m.log2 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right h
  unfold p
  omega

theorem monotone (b : ℕ) : Monotone (cost b) := by
  intro m n h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (grows h) _) (grows (grows h)))
    (grows (Nat.add_le_add_left (grows h) _))

private theorem plenty (c : ℕ) : 20 * (c+20) ≤ 2^(c+20) := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [show c+1+20 = c+20+1 by omega,pow_succ]
    omega

theorem possible (b : ℕ) : ∃ n, cost b n ≤ n := by
  refine ⟨2^(b+20),?_⟩
  have a (n : ℕ) : p n ≤ 2 * n + 3 := by
    have := Nat.log2_le_self n
    unfold p
    omega
  have l : p (2^(b+20)) = 2*(b+20+1)+1 := by unfold p; rw [Nat.log2_two_pow]
  have j := a (p (2^(b+20)))
  have k := a (1+p (2^(b+20)))
  have h := plenty b
  unfold cost
  omega

def fixed (b : ℕ) := Nat.find (possible b)

theorem exact_cost (b : ℕ) : cost b (fixed b) = fixed b := by
  have h : cost b (fixed b) ≤ fixed b := Nat.find_spec (possible b)
  exact Nat.le_antisymm h (Nat.find_min' (possible b) (monotone b h))

end
end Gacs.Paper.Uniform.Template.Boot
