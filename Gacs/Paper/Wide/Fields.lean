module

public import Gacs.Paper.Wide.Receipt

/-! Rows of the §19.7 scalar output. A physical order slice gives its exact unsigned value and independent fixed-width subfields. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bus
open Twelve
open Strong (Word)
variable {s : Twelve.Level}

open Twenty

variable {b : Bus s} {x : Word b.count} {t w v r u : ℕ}

/-- Read from the actual finite work word at its scalar offset. -/
def Holds (b : Bus s) (x : Word b.count) (t w v : ℕ) :=
  t+w ≤ b.orderBits ∧ ∀ i < w, b.bitAt x (t+i) = v.testBit i

theorem Holds.lo (h : b.Holds x t (w+r) (v+2^w*u)) (f : v < 2^w) :
    b.Holds x t w v := by
  refine ⟨by have := h.1; omega, fun i e => ?_⟩
  have m := congrArg (fun a : ℕ => a.testBit i) (low_digit f u)
  rw [h.2 i (by omega)]
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and] using m

theorem Holds.hi (h : b.Holds x t (w+r) (v+2^w*u)) (f : v < 2^w) :
    b.Holds x (t+w) r u := by
  refine ⟨by have := h.1; omega, fun i e => ?_⟩
  rw [Nat.add_assoc,h.2 _ (by omega),← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
    high_digit f]

theorem Holds.value (h : b.Holds x t w v) (f : v < 2^w) :
    b.read x t w = v := by
  have bound := h.1
  have data : Nine.bits (b.order x) t (t+w) = Nine.binary v w := by
    apply List.ext_getElem
    · rw [Nine.slice_size _ _ _ bound, Nine.binary,List.length_ofFn];omega
    intro i l g
    rw [Nine.slice_size _ _ _ bound] at l
    have a := Nine.slice_bit (b.order x) t (t+w) bound i l
    rw [List.getElem?_eq_getElem (by rw [Nine.slice_size _ _ _ bound];exact l)] at a
    have z := h.2 i (by omega)
    rw [bitAt,dite_eq_left (by omega)] at z
    rw [Option.some.inj a]
    exact z.trans (by simp [Nine.binary])
  rw [read,data,Nine.binary_value,Nat.mod_eq_of_lt f]

theorem Holds.first (h : b.Holds x t w v) (hw : 0 < w) :
    b.bitAt x t = decide (v%2 = 1) := by
  simpa only [Nat.add_zero,Nat.testBit_zero] using h.2 0 hw

theorem pack_next {n : ℕ} (f : Fin (n+1) → ℕ) :
    packFields w f = f 0 + 2^w * packFields w (fun i : Fin n => f i.succ) := by
  simp only [packFields,List.finRange_succ,List.foldr_cons,List.foldr_map]

theorem pack_fits {n : ℕ} (f : Fin n → ℕ) (fit : ∀ i, f i < 2^w) :
    packFields w f < 2^(n*w) := by
  induction n with
  | zero => simp [packFields]
  | succ n ih =>
    rw [pack_next,Nat.succ_mul,Nat.add_comm (n*w),pow_add]
    exact digit_fits (fit _) (ih _ fun i => fit i.succ)

/-- Indices follow increasing mailbox order. No assumption relates neighboring opcodes. -/
theorem Holds.field {n : ℕ} {f : Fin n → ℕ}
    (h : b.Holds x t (n*w) (packFields w f)) (fit : ∀ i, f i < 2^w) (i : Fin n) :
    b.Holds x (t+i.val*w) w (f i) := by
  induction n generalizing t with
  | zero => exact i.elim0
  | succ n ih =>
    rw [pack_next,Nat.succ_mul,Nat.add_comm (n*w)] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h.lo (fit 0)
    · have q := ih (h.hi (fit 0)) (fun a => fit a.succ) j
      rw [Fin.val_succ,Nat.succ_mul, Nat.add_comm (j.val*w),← Nat.add_assoc]
      exact q

end Gacs.Paper.Uniform.Bus
