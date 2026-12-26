module

public import Gacs.Paper.Uniform.BootPrefix

/-! I → 19.5. Read back the reply and all three metadata
fields from the scalar output. The only size condition here
is enough physical space for those fields. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

private theorem before {q : ℕ} (w : Word q) (a b i j : ℕ) (v : Bits)
    (e : j ≤ q) (t : j ≤ a) : bits (put w a b v) i j = bits w i j := by
  apply List.ext_getElem
  · rw [slice_size _ _ _ e,slice_size _ _ _ e]
  intro k h _
  rw [slice_size _ _ _ e] at h
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,slice_bit _ _ _ e _ h,
    slice_bit _ _ _ e _ h,outside_write _ _ _ _ _ (by dsimp; omega)]

variable (w : Rows) (x : Sample)
def reserve := 1 + 3 * width x
def fits := reserve x ≤ x.slots.utility
def used (k : ℕ) := bits (out w x) (mark x (k+1)) (mark x k)

theorem full (h : fits x) :
    x.trailer - mark x 0 = 1 ∧ ∀ k, k < 3 → mark x k - mark x (k+1) = width x := by
  change 1+3*width x ≤ x.slots.utility at h
  have r (k : ℕ) : mark x k = Binary.width x.s + (x.slots.utility - (1+k*width x)) := rfl
  constructor
  · rw [r]; unfold Sample.trailer; omega
  intro k e
  interval_cases k <;> rw [r,r] <;> omega

theorem bit (h : fits x) (e : live x) :
    bits (out w x) (mark x 0) x.trailer = [reply w x] := by
  rw [executed,ite_eq_left e,posted,read_write _ _ _ (atUtility.room x) _
    (by rw [(full x h).1]; rfl)]

private theorem readField {q : ℕ} (v : Word q) (i j z : ℕ) (h : j ≤ q) :
    bits (put v i j (Nine.binary z (j - i))) i j = Nine.binary z (j-i) :=
  read_write _ _ _ h _ (by simp [Nine.binary])

theorem amount (h : fits x) (e : live x) : used w x 0 = Nine.binary (length w) (width x) := by
  rw [used,executed,ite_eq_left e,posted]
  simp only [Rows.fill]
  rw [before _ _ _ _ _ _ (top.room x) le_rfl,readField _ _ _ _ (top.room x),(full x h).2 0 (by decide)]

theorem header (h : fits x) (e : live x) : used w x 1 = Nine.binary (p (length w)) (width x) := by
  have := chain x
  rw [used,executed,ite_eq_left e,posted]
  simp only [Rows.fill]
  iterate 2 rw [before _ _ _ _ _ _ (countEnd.room x) (by omega)]
  rw [readField _ _ _ _ (countEnd.room x),(full x h).2 1 (by decide)]

theorem index (h : fits x) (e : live x) : used w x 2 = Nine.binary (ordinal x) (width x) := by
  have := chain x
  rw [used,executed,ite_eq_left e,posted]
  simp only [Rows.fill]
  iterate 3 rw [before _ _ _ _ _ _ (prefixEnd.room x) (by omega)]
  rw [readField _ _ _ _ (prefixEnd.room x),(full x h).2 2 (by decide)]

end
end Gacs.Paper.Uniform.Template.Boot
