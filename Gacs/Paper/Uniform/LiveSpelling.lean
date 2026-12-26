module

public import Gacs.Paper.Uniform.LiveRadix

/-! I → 19.5. A fixed expression computes a variable field's
length, radix or one bit. WidthLoop charges these on the
same machine that reads the program. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Form
open Nine Template
open scoped Classical
noncomputable section

variable {m d : ℕ} {f g : Sample → ℕ}

def bitsNeeded (n : Form m (d+1) f) :
    Form m (d+2) (fun x => bitWidth (f x)) :=
  ⟨fun x => bitWidth (n.value x),n.code.binary 6 (by decide) (Num.lit 0),
    by intro x h; rw [n.right x h]⟩

def radixNeeded (n : Form m (d+1) f) :
    Form m (d+2) (fun x => 2^bitWidth (f x)) :=
  ⟨fun x => 2^bitWidth (n.value x),n.code.binary 7 (by decide) (Num.lit 0),
    by intro x h; rw [n.right x h]⟩

def bitAt (n : Form m d f) (i : Form m d g) :
    Flag m (d+1) (fun x => (f x).testBit (g x)) :=
  ⟨fun x => ((n.value x).testBit (i.value x)).toNat,n.code.binary 8 (by decide) i.code,
    by intro x h; rw [n.right x h,i.right x h]⟩

theorem prior (n : ℕ) : bitWidth (n-1) = Nat.clog 2 n := by
  cases n with
  | zero => simp [bitWidth]
  | succ n => rfl

def clog (n : Form m (d+1) f) :
    Form m (d+3) (fun x => Nat.clog 2 (f x)) :=
  (n.sub (Form.const 1)).bitsNeeded.change (by intro x _; exact prior _)

def radix (n : Form m (d+1) f) :
    Form m (d+3) (fun x => 2^Nat.clog 2 (f x)) :=
  (n.sub (Form.const 1)).radixNeeded.change (by intro x _; rw [prior])

def digitsCount (n : Form m (d+1) f) :
    Form m (d+7) (fun x => (f x).log2+1) :=
  (choose (n.eq (Form.const 0)) (Form.const 1) (n.bitsNeeded.widen (by omega))).change (by
    intro x _
    by_cases h : f x = 0
    · simp [h]
    rw [ite_eq_right h,Process.numeric_length h])

def minimum (a : Form m d f) (b : Form m d g) :
    Form m (d+5) (fun x => min (f x) (g x)) :=
  (choose (a.le b) (a.widen (by omega)) (b.widen (by omega))).change
    (by intro x _; rw [min_def])

end
end Gacs.Paper.Uniform.Live.Form
