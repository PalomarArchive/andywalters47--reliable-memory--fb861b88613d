module

public import Gacs.Paper.S11.Payload
public import Gacs.Paper.S09.Script

/-! Definition 11.5 and the literal binary Frame cost in
Lemma 11.6 (#4049). The lower bound only uses space to fit
the digits themselves. A compressed formula for a constant
would still require accounting for its use by the interpreter. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Nine (digits)

def Q (R n : ℕ) := R^(n+2)

/-- The raw binary digits in §9 have exactly the specified
length, before any separator convention is applied. -/
theorem digits_length (m : ℕ) : (digits m).length = m.log2 + 1 := by
  simp only [digits,Nine.binary,List.length_ofFn]

/-- The colony size requires at least k+2 output bits on
printed level k = n+1. -/
theorem colony_bits {R : ℕ} (r : 2 ≤ R) (n : ℕ) : n+3 ≤ (digits (Q R n)).length := by
  have p : 2^(n+2) ≤ Q R n := Nat.pow_le_pow_left r _
  have d := Nat.lt_log2_self (n := Q R n)
  rw [digits_length]
  by_contra! a
  exact d.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans p)

/-- The binary length of the height 2^m is m+1. -/
theorem height_bits (m : ℕ) : (digits (2^m)).length = m+1 := by
  rw [digits_length,(Nat.log2_eq_iff (by positivity : 2^m ≠ 0)).mpr
    ⟨le_rfl,Nat.pow_lt_pow_right (by decide) (by omega : m < m+1)⟩]

/-- Whatever the constant, at a sufficiently high level
the literal output Qₖ alone is longer than that multiple of
the binary input height. No instruction-set claim is needed. -/
theorem short_frame {R : ℕ} (r : 2 ≤ R) (c : ℕ) :
    ∃ n, c*(digits (n+1)).length < (digits (Q R n)).length := by
  let m := c+c+2
  have big : c*(m+1) < 2^m := by
    unfold m
    rw [pow_add,pow_add]
    have h : c+1 ≤ 2^c := Nat.lt_two_pow_self
    have h' := Nat.mul_le_mul h h
    nlinarith
  have p : 0 < 2^m := by positivity
  refine ⟨2^m-1,lt_of_lt_of_le ?_ (colony_bits r _)⟩
  rw [Nat.sub_add_cancel p,height_bits]
  omega

/-- Under scalar output, the space bound of 11.5 cannot
contain explicitly written colony sizes of (11.9), even if
all other outputs and program text use no space. -/
theorem no_explicit_frame {R : ℕ} (r : 2 ≤ R) (c : ℕ) :
    ¬∃ space : ℕ → ℕ, ∀ n,
      (digits (Q R n)).length ≤ space n ∧ space n ≤ c*(digits (n+1)).length := by
  rintro ⟨s,f⟩
  obtain ⟨n,d⟩ := short_frame r c
  exact d.not_ge ((f n).1.trans (f n).2)

end
end Gacs.Paper.Eleven
